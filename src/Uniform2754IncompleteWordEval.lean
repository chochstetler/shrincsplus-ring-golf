import Uniform2754IncompleteWordInt
import Uniform2754IncompleteKronecker
/-!
The kernel evaluator of the word polynomials of the Incomplete suffix (judeallred-f1, CH40b).

`IncompleteWordInt.table_int` gives the word table of a law through the natural-number polynomials
`wordPoly S Sm av k n = Σ_w u_w (A₀ + A₁ X)^k (B₀ + B₁ X)^n`.  This file evaluates them at a point
`x` by plain list recursions on natural numbers, which the kernel runs on GMP numbers, and proves
the recursions equal to the specification:

* `cRows S X`: the comparison laws `cN` of all the words, by one packed pass per word
  (`cRows_getD`);
* `alphaL`, `betaR`, `betaC`: the superset sums of the centered and fresh laws are linear forms in
  the comparison law (`zN_liveN`, `zN_freshOnN`), so each word costs four dot products per block;
* `blockEval cap (triples S x Sm av rows)`: the table `(k, n) ↦ wordPoly(x)` for `k + n ≤ cap`,
  by running powers (`block_spec`);
* `blockCheck`, `block_ok`: one kernel-checked Boolean per block `(Sm, av)` gives, for every
  `k + n ≤ cap`, the stored number as the value at `x` and the lane bound `wordPoly(1) < x`, which
  is the hypothesis of `IncompleteKronecker.kron_decode`.  The lane bound is proved for every
  entry from one comparison per block: the total weight times a power of the largest `A(1)`, `B(1)`.
-/
namespace Uniform2754.IncompleteWordEval

open Finset Polynomial IncompleteWord IncompleteWordZeta IncompleteLaw IncompleteWordInt

/-! ### Lists of natural numbers -/

/-- Entrywise sum, keeping the longer tail. -/
def addL : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

theorem getD_addL (l m : List ℕ) (i : ℕ) : (addL l m).getD i 0 = l.getD i 0 + m.getD i 0 := by
  induction l generalizing m i with
  | nil => simp [addL]
  | cons a l ih =>
    cases m with
    | nil => simp [addL]
    | cons b m =>
      cases i with
      | zero => simp [addL]
      | succ i => simpa [addL] using ih m i

def addLL : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: m => addL a b :: addLL l m

/-- Entry `(k, n)` of a table by rows. -/
def look (L : List (List ℕ)) (k n : ℕ) : ℕ := (L.getD k []).getD n 0

theorem look_addLL (L M : List (List ℕ)) (k n : ℕ) : look (addLL L M) k n = look L k n + look M k n := by
  unfold look
  induction L generalizing M k with
  | nil => simp [addLL]
  | cons a L ih =>
    cases M with
    | nil => simp [addLL]
    | cons b M =>
      cases k with
      | zero => simp only [addLL, List.getD_cons_zero]; exact getD_addL a b n
      | succ k => simpa [addLL] using ih M k

/-- `c, c b, c b², …`: `m` entries. -/
def rowN (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, c => c :: rowN b m (c * b)

theorem getD_rowN (b m c n : ℕ) : (rowN b m c).getD n 0 = if n < m then c * b ^ n else 0 := by
  induction m generalizing c n with
  | zero => simp [rowN]
  | succ m ih =>
    cases n with
    | zero => simp [rowN]
    | succ n =>
      simp only [rowN, List.getD_cons_succ, ih, Nat.add_lt_add_iff_right]
      split_ifs
      · ring
      · rfl

/-- Row `k` is `c a^k, c a^k b, …`, with `m - k` entries: the pairs `k + n < m`. -/
def termsK (a b : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | m + 1, c => rowN b (m + 1) c :: termsK a b m (c * a)

theorem look_termsK (a b m c k n : ℕ) :
    look (termsK a b m c) k n = if k + n < m then c * a ^ k * b ^ n else 0 := by
  unfold look
  induction m generalizing c k with
  | zero => simp [termsK]
  | succ m ih =>
    cases k with
    | zero =>
      simp only [termsK, List.getD_cons_zero, getD_rowN, zero_add, pow_zero, mul_one]
    | succ k =>
      simp only [termsK, List.getD_cons_succ, ih]
      have : (k + n < m) ↔ (k + 1 + n < m + 1) := by omega
      simp only [this]
      split_ifs
      · ring
      · rfl

/-- The table `(k, n) ↦ Σ u a^k b^n` over a list of triples `(u, a, b)`, for `k + n ≤ cap`. -/
def blockEval (cap : ℕ) : List (ℕ × ℕ × ℕ) → List (List ℕ)
  | [] => []
  | t :: ts => addLL (termsK t.2.1 t.2.2 (cap + 1) t.1) (blockEval cap ts)

theorem look_blockEval (cap : ℕ) (ts : List (ℕ × ℕ × ℕ)) (k n : ℕ) (h : k + n ≤ cap) :
    look (blockEval cap ts) k n = (ts.map fun t => t.1 * t.2.1 ^ k * t.2.2 ^ n).sum := by
  induction ts with
  | nil => simp [blockEval, look]
  | cons t ts ih =>
    simp only [blockEval, look_addLL, look_termsK, ih, List.map_cons, List.sum_cons]
    rw [if_pos (by omega)]

/-! ### The comparison laws of the words -/

/-- Digit `i` in base `X` of a sum of sixteen lanes. -/
theorem digit16 (X : ℕ) (f : ℕ → ℕ) (h : ∀ m, f m < X) (m : ℕ) (hm : m < 16) :
    (∑ j ∈ range 16, f j * X ^ j) / X ^ m % X = f m := by
  have e : (∑ j ∈ range 16, f j * X ^ j) = (∑ j ∈ range 16, C (f j) * (Polynomial.X : ℕ[X]) ^ j).eval X := by
    simp [eval_finsetSum]
  rw [e, IncompleteKronecker.kron_coeff X _ (fun j => ?_) m]
  · simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq (range 16) m]
    simp [hm]
  · simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq (range 16) j]
    split_ifs
    · exact h j
    · exact lt_of_le_of_lt (Nat.zero_le _) (h 0)

/-- The comparison law of the word `a` against the words of a list, packed in base `X`: the weight
of word `k` goes to the lane of its mask. -/
def cPack (X r n : ℕ) (a : Word) : List Word → ℕ → ℕ
  | [], _ => 0
  | b :: bs, k => uniformWt r n k * X ^ cmpMask a b + cPack X r n a bs (k + 1)

theorem cPack_eq (X r n : ℕ) (a : Word) (l : List Word) (k : ℕ) :
    cPack X r n a l k
      = ∑ j ∈ range l.length, uniformWt r n (k + j) * X ^ cmpMask a (l.getD j (0, 0, 0, 0)) := by
  induction l generalizing k with
  | nil => simp [cPack]
  | cons b bs ih =>
    rw [cPack, ih, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun j _ => by rw [add_assoc, add_comm 1 j]

theorem cPack_lanes (S : Spec) (X w : ℕ) :
    cPack X S.r S.count (S.word w) (words S.c S.t) 0 = ∑ m ∈ range 16, cN S w m * X ^ m := by
  rw [cPack_eq]
  unfold cN
  simp only [sum_mul, zero_add]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have : ∀ m ∈ range 16, (if cmpMask (S.word w) (S.word k) = m then uniformWt S.r S.count k else 0) * X ^ m
      = if cmpMask (S.word w) (S.word k) = m then uniformWt S.r S.count k * X ^ cmpMask (S.word w) (S.word k) else 0 := by
    intro m _
    split_ifs with h
    · rw [h]
    · simp
  rw [sum_congr rfl this, sum_ite_eq, if_pos (mem_range.mpr (cmpMask_lt _ _))]
  rfl

theorem cN_le (S : Spec) (w m : ℕ) : cN S w m ≤ S.r := by
  unfold cN
  refine le_trans (sum_le_sum fun k _ => (by split_ifs <;> simp :
    (if cmpMask (S.word w) (S.word k) = m then uniformWt S.r S.count k else 0) ≤ uniformWt S.r S.count k)) ?_
  by_cases h : 0 < S.count
  · exact (uniformWt_sum S.r S.count h).le
  · simp [Nat.eq_zero_of_not_pos h]

/-- The sixteen lanes of a packed law. -/
def unpack (X v : ℕ) : List ℕ := (List.range 16).map fun m => v / X ^ m % X

/-- The comparison laws of all the words of a law, one row of sixteen weights per word. -/
def cRows (S : Spec) (X : ℕ) : List (List ℕ) :=
  (words S.c S.t).map fun a => unpack X (cPack X S.r S.count a (words S.c S.t) 0)

theorem cRows_length (S : Spec) (X : ℕ) : (cRows S X).length = S.count := by
  simp [cRows, Spec.count]

theorem cRows_getD (S : Spec) (X : ℕ) (hX : S.r < X) (w : ℕ) (hw : w < S.count) :
    (cRows S X).getD w [] = (List.range 16).map (cN S w) := by
  have hw' : w < (words S.c S.t).length := hw
  have e : (cRows S X).getD w [] = unpack X (cPack X S.r S.count (S.word w) (words S.c S.t) 0) := by
    simp [cRows, Spec.word, List.getD_eq_getElem?_getD, hw']
  rw [e, cPack_lanes]
  unfold unpack
  refine List.map_congr_left fun m hm => ?_
  exact digit16 X (cN S w) (fun m => lt_of_le_of_lt (cN_le S w m) hX) m (List.mem_range.mp hm)

/-! ### The superset sums as linear forms in the comparison law -/

/-- A sum over masks containing `Sm` of a function supported at one mask `f`. -/
theorem zpick (f Sm : ℕ) (hf : f < 16) (G : ℕ → ℕ) (hG : ∀ M, M ≠ f → G M = 0) :
    (∑ M ∈ range 16, if M &&& Sm = Sm then G M else 0) = if f &&& Sm = Sm then G f else 0 := by
  rw [sum_eq_single f]
  · intro M _ hM
    simp [hG M hM]
  · intro h
    exact absurd (mem_range.mpr hf) h

/-- The coefficient of `c m` in the superset sum at `Sm` of the centered law from `start`. -/
def alphaL (start Sm : ℕ) (s : Bool) (m : ℕ) : ℕ :=
  ∑ d ∈ range 5,
    if start ≤ d ∧ liveMask start d m &&& Sm = Sm ∧ decide (d = 4) = s then 2 ^ (4 - liveLen start d) else 0

theorem zN_liveN (c : ℕ → ℕ) (start Sm : ℕ) (s : Bool) :
    zN (liveN c start) Sm s = ∑ m ∈ range 16, c m * alphaL start Sm s m := by
  unfold zN liveN alphaL
  have e : ∀ M ∈ range 16, (if M &&& Sm = Sm then ∑ m ∈ range 16, ∑ d ∈ range 5,
        (if start ≤ d ∧ liveMask start d m = M ∧ decide (d = 4) = s then c m * 2 ^ (4 - liveLen start d) else 0)
        else 0)
      = ∑ m ∈ range 16, ∑ d ∈ range 5, if M &&& Sm = Sm then
        (if start ≤ d ∧ liveMask start d m = M ∧ decide (d = 4) = s then c m * 2 ^ (4 - liveLen start d) else 0)
        else 0 := by
    intro M _
    split_ifs <;> simp
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [zpick (liveMask start d m) Sm (liveMask_lt start d m)]
  · by_cases h1 : liveMask start d m &&& Sm = Sm <;> by_cases h2 : start ≤ d <;>
      by_cases h3 : decide (d = 4) = s <;> simp [h1, h2, h3]
  · intro M hM
    simp [Ne.symm hM]

/-- The coefficient of `r` in the superset sum of the fresh law on the slots `sel`. -/
def betaR (sel : ℕ → Bool) (Sm : ℕ) (s : Bool) : ℕ :=
  ∑ j ∈ range 4, if sel j = true ∧ (15 ^^^ 2 ^ j) &&& Sm = Sm ∧ false = s then 16 else 0

/-- The coefficient of `c m` in the superset sum of the fresh law on the slots `sel`. -/
def betaC (sel : ℕ → Bool) (Sm : ℕ) (s : Bool) (m : ℕ) : ℕ :=
  ∑ j ∈ range 4, if sel j = true then
    (if sendMask j m &&& Sm = Sm ∧ false = s then 16 else 0) + alphaL (j + 1) Sm s m else 0

theorem zN_add (L1 L2 : NLaw) (Sm : ℕ) (s : Bool) :
    zN (fun M s => L1 M s + L2 M s) Sm s = zN L1 Sm s + zN L2 Sm s := by
  unfold zN
  rw [← sum_add_distrib]
  exact sum_congr rfl fun M _ => by split_ifs <;> simp

theorem zN_freshN (c : ℕ → ℕ) (r j : ℕ) (hj : j < 4) (Sm : ℕ) (s : Bool) :
    zN (freshN c r j) Sm s
      = r * (if (15 ^^^ 2 ^ j) &&& Sm = Sm ∧ false = s then 16 else 0)
        + ∑ m ∈ range 16, c m * ((if sendMask j m &&& Sm = Sm ∧ false = s then 16 else 0) + alphaL (j + 1) Sm s m) := by
  have h15 : 15 ^^^ 2 ^ j < 16 := by interval_cases j <;> decide
  have p1 : (∑ M ∈ range 16, if M &&& Sm = Sm then (if 15 ^^^ 2 ^ j = M ∧ false = s then 16 * r else 0) else 0)
      = r * (if (15 ^^^ 2 ^ j) &&& Sm = Sm ∧ false = s then 16 else 0) := by
    rw [zpick (15 ^^^ 2 ^ j) Sm h15]
    · by_cases h1 : (15 ^^^ 2 ^ j) &&& Sm = Sm <;> by_cases h2 : false = s <;> simp [h1, h2, Nat.mul_comm]
    · intro M hM
      simp [Ne.symm hM]
  have p2 : (∑ M ∈ range 16, if M &&& Sm = Sm then
        (∑ m ∈ range 16, if sendMask j m = M ∧ false = s then c m * 16 else 0) else 0)
      = ∑ m ∈ range 16, c m * (if sendMask j m &&& Sm = Sm ∧ false = s then 16 else 0) := by
    have e : ∀ M ∈ range 16, (if M &&& Sm = Sm then ∑ m ∈ range 16,
          (if sendMask j m = M ∧ false = s then c m * 16 else 0) else 0)
        = ∑ m ∈ range 16, if M &&& Sm = Sm then (if sendMask j m = M ∧ false = s then c m * 16 else 0) else 0 := by
      intro M _
      split_ifs <;> simp
    rw [sum_congr rfl e, sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [zpick (sendMask j m) Sm (sendMask_lt j hj m)]
    · by_cases h1 : sendMask j m &&& Sm = Sm <;> by_cases h2 : false = s <;> simp [h1, h2]
    · intro M hM
      simp [Ne.symm hM]
  have p3 := zN_liveN c (j + 1) Sm s
  unfold zN at p3
  unfold zN freshN
  have e : ∀ M ∈ range 16, (if M &&& Sm = Sm then
        (if 15 ^^^ 2 ^ j = M ∧ false = s then 16 * r else 0)
          + (∑ m ∈ range 16, if sendMask j m = M ∧ false = s then c m * 16 else 0) + liveN c (j + 1) M s else 0)
      = (if M &&& Sm = Sm then (if 15 ^^^ 2 ^ j = M ∧ false = s then 16 * r else 0) else 0)
        + (if M &&& Sm = Sm then (∑ m ∈ range 16, if sendMask j m = M ∧ false = s then c m * 16 else 0) else 0)
        + (if M &&& Sm = Sm then liveN c (j + 1) M s else 0) := by
    intro M _
    split_ifs <;> rfl
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, p1, p2, p3, add_assoc, ← sum_add_distrib,
    Nat.add_left_cancel_iff]
  refine sum_congr rfl fun m _ => ?_
  rw [Nat.mul_add]

theorem zN_freshOnN (c : ℕ → ℕ) (r : ℕ) (sel : ℕ → Bool) (Sm : ℕ) (s : Bool) :
    zN (freshOnN c r sel) Sm s = r * betaR sel Sm s + ∑ m ∈ range 16, c m * betaC sel Sm s m := by
  have e : zN (freshOnN c r sel) Sm s = ∑ j ∈ range 4, if sel j = true then zN (freshN c r j) Sm s else 0 := by
    unfold zN freshOnN
    have e1 : ∀ M ∈ range 16, (if M &&& Sm = Sm then ∑ j ∈ range 4, (if sel j = true then freshN c r j M s else 0) else 0)
        = ∑ j ∈ range 4, if sel j = true then (if M &&& Sm = Sm then freshN c r j M s else 0) else 0 := by
      intro M _
      split_ifs
      · rfl
      · simp
    rw [sum_congr rfl e1, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [e]
  unfold betaR betaC
  simp only [mul_sum]
  rw [sum_comm (s := range 16), ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  by_cases h : sel j = true
  · simp only [h, if_true, true_and]
    rw [zN_freshN c r j (mem_range.mp hj)]
  · simp [h]

/-! ### The triples of a block -/

def dot : List ℕ → List ℕ → ℕ
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0

theorem dot_eq (l m : List ℕ) : dot l m = ∑ i ∈ range l.length, l.getD i 0 * m.getD i 0 := by
  induction l generalizing m with
  | nil => simp [dot]
  | cons a l ih =>
    cases m with
    | nil => simp [dot]
    | cons b m =>
      rw [dot, ih, List.length_cons, sum_range_succ', add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero]

theorem getD_mapRange (f : ℕ → ℕ) (n i : ℕ) (h : i < n) : ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem dot_range (f g : ℕ → ℕ) (n : ℕ) :
    dot ((List.range n).map f) ((List.range n).map g) = ∑ m ∈ range n, f m * g m := by
  rw [dot_eq, List.length_map, List.length_range]
  refine sum_congr rfl fun i hi => ?_
  rw [getD_mapRange f n i (mem_range.mp hi), getD_mapRange g n i (mem_range.mp hi)]

/-- The triples `(u, A(x), B(x))` of the words from their comparison rows: weight, centered
polynomial and fresh polynomial at `x`, given the coefficient lists of the block. -/
def triplesAux (r n x : ℕ) (aF aT bF bT : List ℕ) (rF rT : ℕ) : List (List ℕ) → ℕ → List (ℕ × ℕ × ℕ)
  | [], _ => []
  | c :: cs, k =>
    (uniformWt r n k, dot c aF + dot c aT * x, (r * rF + dot c bF) + (r * rT + dot c bT) * x)
      :: triplesAux r n x aF aT bF bT rF rT cs (k + 1)

/-- The triples of the block `(Sm, av)` of a law at `x`. -/
def triples (S : Spec) (x Sm av : ℕ) (rows : List (List ℕ)) : List (ℕ × ℕ × ℕ) :=
  triplesAux S.r S.count x
    ((List.range 16).map (alphaL 0 Sm false)) ((List.range 16).map (alphaL 0 Sm true))
    ((List.range 16).map (betaC (fun j => !after av j) Sm false))
    ((List.range 16).map (betaC (fun j => !after av j) Sm true))
    (betaR (fun j => !after av j) Sm false) (betaR (fun j => !after av j) Sm true) rows 0

theorem sum_triplesAux (r n x : ℕ) (aF aT bF bT : List ℕ) (rF rT : ℕ) (F : ℕ × ℕ × ℕ → ℕ)
    (rows : List (List ℕ)) (k : ℕ) :
    ((triplesAux r n x aF aT bF bT rF rT rows k).map F).sum
      = ∑ j ∈ range rows.length, F (uniformWt r n (k + j), dot (rows.getD j []) aF + dot (rows.getD j []) aT * x,
          (r * rF + dot (rows.getD j []) bF) + (r * rT + dot (rows.getD j []) bT) * x) := by
  induction rows generalizing k with
  | nil => simp [triplesAux]
  | cons c cs ih =>
    rw [triplesAux, List.map_cons, List.sum_cons, ih, List.length_cons, sum_range_succ', add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    congr 1
    exact sum_congr rfl fun j _ => by rw [add_assoc, add_comm 1 j]

theorem linN_eval (L : NLaw) (Sm x : ℕ) : (linN L Sm).eval x = zN L Sm false + zN L Sm true * x := by
  unfold linN
  rw [eval_add, eval_mul, eval_C, eval_C, eval_X]

theorem wordPoly_eval (S : Spec) (Sm av k n x : ℕ) :
    (wordPoly S Sm av k n).eval x = ∑ w ∈ range S.count, uniformWt S.r S.count w
      * (zN (liveN (cN S w) 0) Sm false + zN (liveN (cN S w) 0) Sm true * x) ^ k
      * (zN (goodN S w av) Sm false + zN (goodN S w av) Sm true * x) ^ n := by
  unfold wordPoly
  simp [eval_finsetSum, linN_eval]

/-- **The block evaluator is the word polynomial at `x`.** -/
theorem block_spec (S : Spec) (X x Sm av cap : ℕ) (hX : S.r < X) (k n : ℕ) (h : k + n ≤ cap) :
    look (blockEval cap (triples S x Sm av (cRows S X))) k n = (wordPoly S Sm av k n).eval x := by
  rw [look_blockEval cap _ k n h, triples, sum_triplesAux, cRows_length, wordPoly_eval]
  refine sum_congr rfl fun w hw => ?_
  rw [cRows_getD S X hX w (mem_range.mp hw)]
  rw [zN_liveN, zN_liveN, goodN, zN_freshOnN, zN_freshOnN, dot_range, dot_range, dot_range, dot_range, zero_add]

/-! ### The lane bound and the decode of a block -/

def sumU : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | t :: ts => t.1 + sumU ts

/-- An upper bound of all the `a` and `b` of a list of triples, at least one. -/
def mx : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | t :: ts => max (max t.2.1 t.2.2) (mx ts)

theorem one_le_mx (ts : List (ℕ × ℕ × ℕ)) : 1 ≤ mx ts := by
  cases ts with
  | nil => exact le_rfl
  | cons t ts => exact le_trans (one_le_mx ts) (le_max_right _ _)

theorem sum_le_bound (ts : List (ℕ × ℕ × ℕ)) (k n cap : ℕ) (h : k + n ≤ cap) :
    (ts.map fun t => t.1 * t.2.1 ^ k * t.2.2 ^ n).sum ≤ sumU ts * mx ts ^ cap := by
  induction ts with
  | nil => simp [sumU]
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, sumU, add_mul]
    have hM : mx ts ≤ mx (t :: ts) := le_max_right _ _
    have ha : t.2.1 ≤ mx (t :: ts) := le_trans (le_max_left _ _) (le_max_left _ _)
    have hb : t.2.2 ≤ mx (t :: ts) := le_trans (le_max_right _ _) (le_max_left _ _)
    have h1 : t.2.1 ^ k * t.2.2 ^ n ≤ mx (t :: ts) ^ cap :=
      calc t.2.1 ^ k * t.2.2 ^ n ≤ mx (t :: ts) ^ k * mx (t :: ts) ^ n :=
            Nat.mul_le_mul (Nat.pow_le_pow_left ha k) (Nat.pow_le_pow_left hb n)
        _ = mx (t :: ts) ^ (k + n) := (pow_add _ _ _).symm
        _ ≤ mx (t :: ts) ^ cap := Nat.pow_le_pow_right (one_le_mx _) h
    refine Nat.add_le_add ?_ (le_trans ih (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hM cap)))
    rw [mul_assoc]
    exact Nat.mul_le_mul le_rfl h1

/-- The check of one block `(Sm, av)`: the stored table `V` is the block at `x`, and the lanes of
width `x` are wide enough for every coefficient. -/
def blockCheck (S : Spec) (x cap Sm av : ℕ) (rows V : List (List ℕ)) : Bool :=
  decide (blockEval cap (triples S x Sm av rows) = V)
    && decide (sumU (triples S 1 Sm av rows) * mx (triples S 1 Sm av rows) ^ cap < x)

/-- **A checked block decodes to the coefficients of the word polynomial.** -/
theorem block_ok (S : Spec) (X x cap Sm av : ℕ) (hX : S.r < X) (V : List (List ℕ))
    (hc : blockCheck S x cap Sm av (cRows S X) V = true) (k n : ℕ) (h : k + n ≤ cap) :
    look V k n = (wordPoly S Sm av k n).eval x ∧ (wordPoly S Sm av k n).eval 1 < x := by
  unfold blockCheck at hc
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
  refine ⟨by rw [← hc.1, block_spec S X x Sm av cap hX k n h], lt_of_le_of_lt ?_ hc.2⟩
  rw [← block_spec S X 1 Sm av cap hX k n h, look_blockEval cap _ k n h]
  exact sum_le_bound _ k n cap h

#print axioms block_ok

end Uniform2754.IncompleteWordEval
