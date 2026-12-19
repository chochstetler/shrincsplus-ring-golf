import Uniform2754IncompleteWordEval
import Mathlib.Tactic.Linarith
/-!
The word table of the Incomplete suffix from checked blocks (judeallred-f1, CH40b).

`IncompleteWordEval.block_ok` turns one kernel check per block `(Sm, av)` into the values at `x` of
the word polynomials.  This file combines the blocks over the masks `Sm` containing a mask `M`
with the Möbius signs, on the packed numbers, and decodes the result:

* `numer S good M k n i`: the numerator of the table entry over `den S k n`, a natural number
  (`table_numer`), bounded by a coefficient of the word polynomial at `Sm = M` (`numer_le`, from
  `d M ≤ zD d M`), hence below `x` on a checked block;
* `sub_decode`: if `N i + Pneg.coeff i = Ppos.coeff i` and every `N i < x`, the digits of
  `Ppos(x) - Pneg(x)` in base `x` are the `N i`;
* `combine V good M`: the positive blocks minus the negative blocks, entry by entry;
* `word_table_ok`: with every block checked, each entry of the word table of the law is a digit of
  `combine` over `den`.
-/
namespace Uniform2754.IncompleteWordTable

open Finset Polynomial IncompleteWord IncompleteWordZeta IncompleteLaw IncompleteWordInt IncompleteWordEval

/-! ### Subtraction of packed polynomials -/

/-- **Decode of a difference.**  If the `N i` are the coefficientwise differences of two
natural-number polynomials and are all below `x`, they are the digits of the difference of the
values at `x`. -/
theorem sub_decode (Ppos Pneg : ℕ[X]) (N : ℕ → ℕ) (x : ℕ) (h : ∀ i, N i + Pneg.coeff i = Ppos.coeff i)
    (hx : ∀ i, N i < x) (i : ℕ) : (Ppos.eval x - Pneg.eval x) / x ^ i % x = N i := by
  let Q : ℕ[X] := ∑ j ∈ range (Ppos.natDegree + 1), C (N j) * X ^ j
  have hQ : ∀ j, Q.coeff j = N j := by
    intro j
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq (range (Ppos.natDegree + 1)) j]
    split_ifs with hj
    · rfl
    · have : Ppos.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by
        rw [mem_range] at hj; omega)
      have := h j
      omega
  have e : Q + Pneg = Ppos := by
    ext j
    rw [coeff_add, hQ, h]
  have e2 : Ppos.eval x - Pneg.eval x = Q.eval x := by
    rw [← e, eval_add, Nat.add_sub_cancel]
  rw [e2, IncompleteKronecker.kron_coeff x Q (fun j => by rw [hQ]; exact hx j) i, hQ]

/-! ### The numerators of the table -/

/-- The signed sum of coefficients of `table_int`. -/
noncomputable def zsum (S : Spec) (good : Bool) (M k n i : ℕ) : ℤ :=
  ∑ Sm ∈ range 16, mob M Sm *
    (if good then ((wordPoly S Sm (M % 8) k n).coeff i : ℤ)
     else ((wordPoly S Sm 0 k n).coeff i : ℤ) - ((wordPoly S Sm (M % 8) k n).coeff i : ℤ))

/-- The numerator of an entry of the word table over `den`. -/
noncomputable def numer (S : Spec) (good : Bool) (M k n i : ℕ) : ℕ := (zsum S good M k n i).toNat

theorem table_zsum (S : Spec) (hr : 0 < S.r) (good : Bool) (M k n i : ℕ) (hM : M < 16) :
    ((table (range S.count) S.comp S.fee good M k n i : ℚ≥0) : ℚ) = (zsum S good M k n i : ℚ) / den S k n := by
  rw [table_int S hr good M k n i hM]
  congr 1
  unfold zsum
  rw [Int.cast_sum]
  refine sum_congr rfl fun Sm _ => ?_
  cases good <;> simp

theorem zsum_nonneg (S : Spec) (hr : 0 < S.r) (good : Bool) (M k n i : ℕ) (hM : M < 16) :
    0 ≤ zsum S good M k n i := by
  have h := table_zsum S hr good M k n i hM
  have hd : (0 : ℚ) < den S k n := by exact_mod_cast den_pos S hr k n
  have h0 : (0 : ℚ) ≤ ((table (range S.count) S.comp S.fee good M k n i : ℚ≥0) : ℚ) := NNRat.coe_nonneg _
  have e : (zsum S good M k n i : ℚ)
      = ((table (range S.count) S.comp S.fee good M k n i : ℚ≥0) : ℚ) * den S k n := by
    rw [h, div_mul_cancel₀ _ hd.ne']
  have : (0 : ℚ) ≤ zsum S good M k n i := by rw [e]; exact mul_nonneg h0 hd.le
  exact_mod_cast this

theorem numer_cast (S : Spec) (hr : 0 < S.r) (good : Bool) (M k n i : ℕ) (hM : M < 16) :
    (numer S good M k n i : ℤ) = zsum S good M k n i :=
  Int.toNat_of_nonneg (zsum_nonneg S hr good M k n i hM)

/-- **The entries of the word table are natural numbers over `den`.** -/
theorem table_numer (S : Spec) (hr : 0 < S.r) (good : Bool) (M k n i : ℕ) (hM : M < 16) :
    table (range S.count) S.comp S.fee good M k n i = (numer S good M k n i : ℚ≥0) / den S k n := by
  apply NNRat.coe_injective
  rw [table_zsum S hr good M k n i hM, ← numer_cast S hr good M k n i hM]
  push_cast
  rfl

/-! ### Each entry is at most the superset sum at its own mask -/

theorem le_zD (d : Dist) (M I : ℕ) (hM : M < 16) : d M I ≤ zD d M I := by
  unfold zD
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun T => if T &&& M = M then d T I else 0)
    (fun _ _ => zero_le) (mem_range.mpr hM))
  simp

theorem and_low : ∀ M < 16, M &&& (M % 8) = M % 8 := by decide +kernel

/-- The fresh law that bounds an entry: the good law of its own failures, or the full law. -/
theorem tensor_le (p : ℕ → ℚ≥0) (fee : ℚ≥0) (good : Bool) (M k n i : ℕ) (hM : M < 16) :
    tensor p fee good M k n i
      ≤ (C fee * lawPoly (live p 0) M ^ k
          * lawPoly (freshOn p fun j => !after (if good then M % 8 else 0) j) M ^ n).coeff i
        * (n.factorial : ℚ≥0)⁻¹ := by
  have ha : M % 8 < 16 := by omega
  unfold tensor
  cases good
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [after_zero, ← total_zeta p fee (M % 8) M hM ha (and_low M hM) k n i]
    exact le_trans (le_zD _ M i hM) le_self_add
  · simp only [↓reduceIte]
    rw [← good_zeta p fee (M % 8) M hM ha (and_low M hM) k n i]
    exact le_zD _ M i hM

theorem numer_le (S : Spec) (hr : 0 < S.r) (good : Bool) (M k n i : ℕ) (hM : M < 16) :
    numer S good M k n i ≤ (wordPoly S M (if good then M % 8 else 0) k n).coeff i := by
  have hd : (0 : ℚ) < den S k n := by exact_mod_cast den_pos S hr k n
  have h1 : ((table (range S.count) S.comp S.fee good M k n i : ℚ≥0) : ℚ)
      ≤ ((wordPoly S M (if good then M % 8 else 0) k n).coeff i : ℚ) / den S k n := by
    rw [← sum_word_coeff S hr M (if good then M % 8 else 0) k n i]
    unfold table
    rw [NNRat.cast_sum]
    exact sum_le_sum fun w _ => NNRat.cast_le.mpr (tensor_le (S.comp w) (S.fee w) good M k n i hM)
  rw [table_numer S hr good M k n i hM] at h1
  push_cast at h1
  have h2 := (div_le_div_iff_of_pos_right hd).mp h1
  exact_mod_cast h2

/-! ### Combining the blocks -/

/-- Entrywise truncated difference, on the shape of the first list. -/
def subL : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a - b) :: subL l m

theorem getD_subL (l m : List ℕ) (i : ℕ) : (subL l m).getD i 0 = l.getD i 0 - m.getD i 0 := by
  induction l generalizing m i with
  | nil => simp [subL]
  | cons a l ih =>
    cases m with
    | nil => simp [subL]
    | cons b m =>
      cases i with
      | zero => simp [subL]
      | succ i => simpa [subL] using ih m i

def subLL : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | [], _ => []
  | a :: l, [] => a :: l
  | a :: l, b :: m => subL a b :: subLL l m

theorem look_subLL (L M : List (List ℕ)) (k n : ℕ) : look (subLL L M) k n = look L k n - look M k n := by
  unfold look
  induction L generalizing M k with
  | nil => simp [subLL]
  | cons a L ih =>
    cases M with
    | nil => simp [subLL]
    | cons b M =>
      cases k with
      | zero => simp only [subLL, List.getD_cons_zero]; exact getD_subL a b n
      | succ k => simpa [subLL] using ih M k

/-- The sum of the tables `f Sm` over the selected `Sm` of a list. -/
def sumT (sel : ℕ → Bool) (f : ℕ → List (List ℕ)) : List ℕ → List (List ℕ)
  | [] => []
  | Sm :: l => if sel Sm then addLL (f Sm) (sumT sel f l) else sumT sel f l

theorem look_sumT (sel : ℕ → Bool) (f : ℕ → List (List ℕ)) (l : List ℕ) (k n : ℕ) :
    look (sumT sel f l) k n = (l.map fun Sm => if sel Sm then look (f Sm) k n else 0).sum := by
  induction l with
  | nil => simp [sumT, look]
  | cons Sm l ih =>
    rw [sumT, List.map_cons, List.sum_cons, ← ih]
    split_ifs
    · rw [look_addLL]
    · rw [zero_add]

theorem list_sum_range (g : ℕ → ℕ) (n : ℕ) : ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- The masks containing `M` at even and at odd distance. -/
def posS (M Sm : ℕ) : Bool := decide (Sm &&& M = M ∧ (pc Sm + pc M) % 2 = 0)
def negS (M Sm : ℕ) : Bool := decide (Sm &&& M = M ∧ (pc Sm + pc M) % 2 = 1)

theorem mob_split : ∀ M < 16, ∀ Sm < 16,
    mob M Sm = (if posS M Sm = true then 1 else 0) - (if negS M Sm = true then 1 else 0) := by decide +kernel

theorem posS_sub (M Sm : ℕ) (h : posS M Sm = true) : Sm &&& M = M := (of_decide_eq_true h).1
theorem negS_sub (M Sm : ℕ) (h : negS M Sm = true) : Sm &&& M = M := (of_decide_eq_true h).1

/-- The table of the entries `(good, M)`: the blocks at even distance minus the blocks at odd
distance; for the other component, the full law minus the good law. -/
def combine (V : ℕ → ℕ → List (List ℕ)) (good : Bool) (M : ℕ) : List (List ℕ) :=
  if good then
    subLL (sumT (posS M) (fun Sm => V Sm (M % 8)) (List.range 16))
      (sumT (negS M) (fun Sm => V Sm (M % 8)) (List.range 16))
  else
    subLL (addLL (sumT (posS M) (fun Sm => V Sm 0) (List.range 16))
        (sumT (negS M) (fun Sm => V Sm (M % 8)) (List.range 16)))
      (addLL (sumT (negS M) (fun Sm => V Sm 0) (List.range 16))
        (sumT (posS M) (fun Sm => V Sm (M % 8)) (List.range 16)))

/-- The positive and the negative polynomial of an entry. -/
noncomputable def polyP (S : Spec) (good : Bool) (M k n : ℕ) : ℕ[X] :=
  ∑ Sm ∈ range 16, ((if posS M Sm = true then wordPoly S Sm (if good then M % 8 else 0) k n else 0)
    + (if good then 0 else if negS M Sm = true then wordPoly S Sm (M % 8) k n else 0))

noncomputable def polyN (S : Spec) (good : Bool) (M k n : ℕ) : ℕ[X] :=
  ∑ Sm ∈ range 16, ((if negS M Sm = true then wordPoly S Sm (if good then M % 8 else 0) k n else 0)
    + (if good then 0 else if posS M Sm = true then wordPoly S Sm (M % 8) k n else 0))

theorem numer_split (S : Spec) (hr : 0 < S.r) (good : Bool) (M k n i : ℕ) (hM : M < 16) :
    numer S good M k n i + (polyN S good M k n).coeff i = (polyP S good M k n).coeff i := by
  have h := numer_cast S hr good M k n i hM
  have e : zsum S good M k n i = ((polyP S good M k n).coeff i : ℤ) - ((polyN S good M k n).coeff i : ℤ) := by
    unfold zsum polyP polyN
    rw [finsetSum_coeff, finsetSum_coeff, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun Sm hSm => ?_
    rw [mob_split M hM Sm (mem_range.mp hSm)]
    cases good <;> cases posS M Sm <;> cases negS M Sm <;> simp
  omega

theorem look_combine (S : Spec) (x : ℕ) (V : ℕ → ℕ → List (List ℕ)) (good : Bool) (M k n : ℕ) (hM : M < 16)
    (hV : ∀ Sm < 16, ∀ av < 8, Sm &&& av = av → look (V Sm av) k n = (wordPoly S Sm av k n).eval x) :
    look (combine V good M) k n = (polyP S good M k n).eval x - (polyN S good M k n).eval x := by
  have ha : M % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hp : ∀ Sm ∈ range 16, ∀ av, (av = 0 ∨ av = M % 8) →
      (if posS M Sm = true then look (V Sm av) k n else 0)
        = if posS M Sm = true then (wordPoly S Sm av k n).eval x else 0 := by
    intro Sm hSm av hav
    split_ifs with h
    · refine hV Sm (mem_range.mp hSm) av (by rcases hav with h | h <;> omega) ?_
      rcases hav with h0 | h0
      · rw [h0]; exact Nat.and_zero _
      · rw [h0]; exact sub_low M hM Sm (mem_range.mp hSm) (posS_sub M Sm h)
    · rfl
  have hn : ∀ Sm ∈ range 16, ∀ av, (av = 0 ∨ av = M % 8) →
      (if negS M Sm = true then look (V Sm av) k n else 0)
        = if negS M Sm = true then (wordPoly S Sm av k n).eval x else 0 := by
    intro Sm hSm av hav
    split_ifs with h
    · refine hV Sm (mem_range.mp hSm) av (by rcases hav with h | h <;> omega) ?_
      rcases hav with h0 | h0
      · rw [h0]; exact Nat.and_zero _
      · rw [h0]; exact sub_low M hM Sm (mem_range.mp hSm) (negS_sub M Sm h)
    · rfl
  unfold combine polyP polyN
  cases good
  · simp only [Bool.false_eq_true, ↓reduceIte, look_subLL, look_addLL, look_sumT, list_sum_range,
      eval_finsetSum, eval_add, sum_add_distrib]
    rw [sum_congr rfl fun Sm h => hp Sm h 0 (Or.inl rfl), sum_congr rfl fun Sm h => hn Sm h 0 (Or.inl rfl),
      sum_congr rfl fun Sm h => hp Sm h (M % 8) (Or.inr rfl), sum_congr rfl fun Sm h => hn Sm h (M % 8) (Or.inr rfl)]
    simp only [apply_ite (eval x), eval_zero]
  · simp only [↓reduceIte, look_subLL, look_sumT, list_sum_range, eval_finsetSum, add_zero]
    rw [sum_congr rfl fun Sm h => hp Sm h (M % 8) (Or.inr rfl), sum_congr rfl fun Sm h => hn Sm h (M % 8) (Or.inr rfl)]
    simp only [apply_ite (eval x), eval_zero]

/-- **The word table from checked blocks.**  If every block `(Sm, av)` with `av ⊆ Sm` holds the
values at `x` of its word polynomials and passes the lane bound, every entry of the word table of
the law with `k + n ≤ cap` is a digit in base `x` of the combined table, over `den`. -/
theorem word_table_ok (S : Spec) (hr : 0 < S.r) (x cap : ℕ) (V : ℕ → ℕ → List (List ℕ))
    (hV : ∀ Sm < 16, ∀ av < 8, Sm &&& av = av → ∀ k n, k + n ≤ cap →
      look (V Sm av) k n = (wordPoly S Sm av k n).eval x ∧ (wordPoly S Sm av k n).eval 1 < x)
    (good : Bool) (M k n i : ℕ) (hM : M < 16) (h : k + n ≤ cap) :
    table (range S.count) S.comp S.fee good M k n i
      = ((look (combine V good M) k n / x ^ i % x : ℕ) : ℚ≥0) / den S k n := by
  rw [table_numer S hr good M k n i hM]
  congr 2
  rw [look_combine S x V good M k n hM fun Sm hSm av hav hs => (hV Sm hSm av hav hs k n h).1]
  refine (sub_decode _ _ (numer S good M k n) x (fun j => numer_split S hr good M k n j hM) (fun j => ?_) i).symm
  have ha : (if good then M % 8 else 0) < 8 := by split_ifs <;> omega
  have hs : M &&& (if good then M % 8 else 0) = (if good then M % 8 else 0) := by
    split_ifs
    · exact and_low M hM
    · exact Nat.and_zero _
  exact lt_of_le_of_lt (le_trans (numer_le S hr good M k n j hM) (IncompleteKronecker.coeff_le_eval_one _ j))
    (hV M hM _ ha hs k n h).2

#print axioms table_numer
#print axioms numer_le
#print axioms word_table_ok

end Uniform2754.IncompleteWordTable
