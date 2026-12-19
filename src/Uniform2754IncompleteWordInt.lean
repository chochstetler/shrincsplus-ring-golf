import Uniform2754IncompleteSpec
import Uniform2754IncompleteWordZeta
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FieldSimp
/-!
The word table of the Incomplete suffix over the integers (judeallred-f1, CH40b).

`IncompleteWordZeta.tensor_closed` gives every entry of the word table as a signed sum of
coefficients of products of linear polynomials over `ℚ≥0`.  For the Lean-generated laws
(`IncompleteLaw.Spec`) every number in those polynomials is an integer over a fixed denominator:
the comparison law is `cN / r`, a centered label is `liveN / (16 r)` and a fresh activation is
`freshN / (32 r)`.  This file clears the denominators:

* `live_int`, `fresh_int`, `freshOn_int`: the laws as natural numbers over `16 r` and `32 r`;
* `wordPoly S Sm av k n : ℕ[X]`: the sum over the words of the law of
  `u (A₀ + A₁ X)^k (B₀ + B₁ X)^n`, with `u` the weight of the word and `A`, `B` the integer superset
  sums at the mask `Sm` of its centered law and of its fresh law avoiding the slots after `av`;
* `table_int`: every entry of the word table of a law is the signed sum over `Sm` of coefficients of
  `wordPoly`, divided by `den S k n = r (16 r)^k (32 r)^n n!`.

So the word table is a statement about natural-number polynomials, which
`Uniform2754IncompleteKronecker` evaluates in the kernel.
-/
namespace Uniform2754.IncompleteWordInt

open Finset Polynomial IncompleteWord IncompleteWordZeta IncompleteLaw

/-- A law in natural numbers. -/
abbrev NLaw := ℕ → Bool → ℕ

/-- The centered law times `16 r`, for a comparison law `c / r`. -/
def liveN (c : ℕ → ℕ) (start : ℕ) : NLaw := fun M s =>
  ∑ m ∈ range 16, ∑ d ∈ range 5,
    if start ≤ d ∧ liveMask start d m = M ∧ decide (d = 4) = s then c m * 2 ^ (4 - liveLen start d) else 0

/-- The fresh law times `32 r`. -/
def freshN (c : ℕ → ℕ) (r j : ℕ) : NLaw := fun M s =>
  (if 15 ^^^ 2 ^ j = M ∧ false = s then 16 * r else 0)
    + (∑ m ∈ range 16, if sendMask j m = M ∧ false = s then c m * 16 else 0)
    + liveN c (j + 1) M s

def freshOnN (c : ℕ → ℕ) (r : ℕ) (sel : ℕ → Bool) : NLaw := fun M s =>
  ∑ j ∈ range 4, if sel j then freshN c r j M s else 0

/-- A natural-number law summed over the masks containing `S`. -/
def zN (L : NLaw) (S : ℕ) (s : Bool) : ℕ := ∑ M ∈ range 16, if M &&& S = S then L M s else 0

theorem liveLen_le (start d : ℕ) : liveLen start d ≤ 4 := by
  unfold liveLen
  split_ifs <;> omega

theorem half_pow (l : ℕ) (h : l ≤ 4) : (2⁻¹ : ℚ≥0) ^ l = (2 ^ (4 - l) : ℕ) / 16 := by
  apply NNRat.coe_injective
  interval_cases l <;> norm_num

variable {p : ℕ → ℚ≥0} {c : ℕ → ℕ} {r : ℕ}

theorem live_int (hr : r ≠ 0) (hp : ∀ m, p m = (c m : ℚ≥0) / r) (start M : ℕ) (s : Bool) :
    live p start M s = (liveN c start M s : ℚ≥0) / ((16 * r : ℕ) : ℚ≥0) := by
  unfold live liveN
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl fun d _ => ?_
  have hr' : (r : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hr
  split_ifs
  · rw [hp, half_pow _ (liveLen_le start d)]
    push_cast
    field_simp
  · simp

private theorem q1 (r : ℚ≥0) (hr : r ≠ 0) : (2⁻¹ : ℚ≥0) = 16 * r / (32 * r) := by
  field_simp; ring

private theorem q2 (x r : ℚ≥0) (hr : r ≠ 0) : x / r * 2⁻¹ = x * 16 / (32 * r) := by
  field_simp; ring

private theorem q3 (x r : ℚ≥0) (hr : r ≠ 0) : x / (16 * r) * 2⁻¹ = x / (32 * r) := by
  field_simp; ring

theorem fresh_int (hr : r ≠ 0) (hp : ∀ m, p m = (c m : ℚ≥0) / r) (j M : ℕ) (s : Bool) :
    fresh p j M s = (freshN c r j M s : ℚ≥0) / ((32 * r : ℕ) : ℚ≥0) := by
  unfold fresh freshN
  have hr' : (r : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [live_int hr hp]
  push_cast
  rw [add_div, add_div, sum_div, q3 _ _ hr']
  congr 2
  · split_ifs
    · exact q1 _ hr'
    · simp
  · refine sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [hp, q2 _ _ hr']
    · simp

theorem freshOn_int (hr : r ≠ 0) (hp : ∀ m, p m = (c m : ℚ≥0) / r) (sel : ℕ → Bool) (M : ℕ) (s : Bool) :
    freshOn p sel M s = (freshOnN c r sel M s : ℚ≥0) / ((32 * r : ℕ) : ℚ≥0) := by
  unfold freshOn freshOnN
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · exact fresh_int hr hp j M s
  · simp

/-- Superset sums of a law over a common denominator. -/
theorem zL_int {L : Law} {LN : NLaw} {d : ℚ≥0} (h : ∀ M s, L M s = (LN M s : ℚ≥0) / d) (S : ℕ) (s : Bool) :
    zL L S s = (zN LN S s : ℚ≥0) / d := by
  unfold zL zN
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl fun M _ => ?_
  split_ifs
  · exact h M s
  · simp

/-- The linear polynomial of a natural-number law at `S`. -/
noncomputable def linN (LN : NLaw) (S : ℕ) : ℕ[X] := C (zN LN S false) + C (zN LN S true) * X

theorem lawPoly_int {L : Law} {LN : NLaw} {d : ℚ≥0} (h : ∀ M s, L M s = (LN M s : ℚ≥0) / d) (S : ℕ) :
    lawPoly L S = C d⁻¹ * (linN LN S).map (Nat.castRingHom ℚ≥0) := by
  unfold lawPoly linN
  rw [zL_int h, zL_int h]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_X, Nat.coe_castRingHom, div_eq_mul_inv, C_mul]
  ring

/-- One word over the integers: the coefficient of the closed form is a natural number over the
common denominator. -/
theorem word_coeff {L1 L2 : Law} {N1 N2 : NLaw} {d1 d2 : ℚ≥0} (h1 : ∀ M s, L1 M s = (N1 M s : ℚ≥0) / d1)
    (h2 : ∀ M s, L2 M s = (N2 M s : ℚ≥0) / d2) (u : ℕ) (r0 : ℚ≥0) (S k n i : ℕ) :
    (C ((u : ℚ≥0) / r0) * lawPoly L1 S ^ k * lawPoly L2 S ^ n).coeff i * (n.factorial : ℚ≥0)⁻¹
      = (((C u * linN N1 S ^ k * linN N2 S ^ n).coeff i : ℕ) : ℚ≥0) / (r0 * d1 ^ k * d2 ^ n * n.factorial) := by
  rw [lawPoly_int h1, lawPoly_int h2]
  have e : C ((u : ℚ≥0) / r0) * (C d1⁻¹ * (linN N1 S).map (Nat.castRingHom ℚ≥0)) ^ k
        * (C d2⁻¹ * (linN N2 S).map (Nat.castRingHom ℚ≥0)) ^ n
      = C (r0⁻¹ * d1⁻¹ ^ k * d2⁻¹ ^ n) * (C u * linN N1 S ^ k * linN N2 S ^ n).map (Nat.castRingHom ℚ≥0) := by
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Nat.coe_castRingHom, div_eq_mul_inv, C_mul, C_pow, mul_pow]
    ring
  rw [e, coeff_C_mul, coeff_map, eq_natCast, div_eq_mul_inv, mul_inv, mul_inv, mul_inv, inv_pow, inv_pow]
  ring

/-! ### The laws of a `Spec` -/

/-- The comparison law of word `w` times `r`. -/
def cN (S : Spec) (w m : ℕ) : ℕ :=
  ∑ k ∈ range S.count, if cmpMask (S.word w) (S.word k) = m then uniformWt S.r S.count k else 0

theorem comp_int (S : Spec) (w m : ℕ) : S.comp w m = (cN S w m : ℚ≥0) / S.r := by
  unfold Spec.comp cN
  push_cast
  rfl

/-- The fresh law of a word that avoids the slots after the failures `av`, times `32 r`. -/
def goodN (S : Spec) (w av : ℕ) : NLaw := freshOnN (cN S w) S.r fun j => !after av j

/-- The word polynomial of a law: over the words, weight times the centered polynomial to the
`k` times the fresh polynomial to the `n`. -/
noncomputable def wordPoly (S : Spec) (Sm av k n : ℕ) : ℕ[X] :=
  ∑ w ∈ range S.count,
    C (uniformWt S.r S.count w) * linN (liveN (cN S w) 0) Sm ^ k * linN (goodN S w av) Sm ^ n

/-- The common denominator of the entries `(k, n)` of the word table. -/
def den (S : Spec) (k n : ℕ) : ℕ := S.r * (16 * S.r) ^ k * (32 * S.r) ^ n * n.factorial

theorem den_pos (S : Spec) (hr : 0 < S.r) (k n : ℕ) : 0 < den S k n := by
  unfold den
  positivity

theorem after_zero : (fun j => !after 0 j) = fun _ => true := by
  funext j
  simp [after]

/-- The good component of the table at a superset mask, summed over the words. -/
theorem sum_word_coeff (S : Spec) (hr : 0 < S.r) (Sm av k n i : ℕ) :
    ∑ w ∈ range S.count,
      (((C (S.fee w) * lawPoly (live (S.comp w) 0) Sm ^ k
          * lawPoly (freshOn (S.comp w) fun j => !after av j) Sm ^ n).coeff i
        * (n.factorial : ℚ≥0)⁻¹ : ℚ≥0) : ℚ)
      = ((wordPoly S Sm av k n).coeff i : ℚ) / den S k n := by
  have hr' : S.r ≠ 0 := hr.ne'
  unfold wordPoly den
  rw [finsetSum_coeff, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun w _ => ?_
  have := word_coeff (live_int hr' (comp_int S w) 0) (freshOn_int hr' (comp_int S w) fun j => !after av j)
    (uniformWt S.r S.count w) S.r Sm k n i
  unfold Spec.fee
  rw [this]
  push_cast
  rfl

/-- **The word table over the integers.**  Every entry of the word table of a law is a signed sum of
coefficients of the natural-number polynomials `wordPoly`, over the denominator `den`. -/
theorem table_int (S : Spec) (hr : 0 < S.r) (good : Bool) (M k n i : ℕ) (hM : M < 16) :
    ((table (range S.count) S.comp S.fee good M k n i : ℚ≥0) : ℚ)
      = (∑ Sm ∈ range 16, (mob M Sm : ℚ) *
          (if good then ((wordPoly S Sm (M % 8) k n).coeff i : ℚ)
           else ((wordPoly S Sm 0 k n).coeff i : ℚ) - ((wordPoly S Sm (M % 8) k n).coeff i : ℚ)))
        / den S k n := by
  unfold table
  rw [NNRat.cast_sum, sum_congr rfl fun w _ => tensor_closed (S.comp w) (S.fee w) good M k n i hM,
    sum_comm, sum_div]
  refine sum_congr rfl fun Sm _ => ?_
  rw [← mul_sum, mul_div_assoc]
  congr 1
  cases good
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sum_sub_distrib, sum_word_coeff S hr, ← after_zero, sum_word_coeff S hr, sub_div]
  · simp only [↓reduceIte]
    exact sum_word_coeff S hr Sm (M % 8) k n i

#print axioms table_int

end Uniform2754.IncompleteWordInt
