import Uniform2754IncompleteWord
import Mathlib.Algebra.Polynomial.Coeff
/-!
The word table of the Incomplete suffix in closed form, through the superset sum over failure
masks (judeallred-f1, CH40b).

`IncompleteWord.tensor` composes the labels of a word by `push`, which intersects failure masks:
a convolution over the AND of four-bit masks.  Summing a distribution over the masks that contain a
fixed set `S` (`zD`) turns that convolution into a product: `push_zeta`.  So for every `S` that
contains the recorded failures, the `k` incoming centers and the `n` fresh labels of a word give a
product of polynomials in the survivor count:

* `start_zeta`: `zD (start p fee avoid k) S = fee * (a₀ + a₁ y)^k`;
* `good_zeta`, `total_zeta`: after `n` fresh labels, the good component and the sum of both
  components are `fee * (a₀ + a₁ y)^k * (b₀ + b₁ y)^n / n!`, with the good or the full fresh law.

Here `a, b` are superset sums of the laws (`zL`).  This replaces the per-word recursion of
`pack_join_round_rank.cpp` (about 1.8 s of binary64 per cut, out of reach of the kernel) by
`2 × 16` small polynomials per word.
-/
namespace Uniform2754.IncompleteWordZeta

open Finset Polynomial IncompleteWord

/-- A distribution summed over the masks containing `S`. -/
def zD (d : Dist) (S I : ℕ) : ℚ≥0 := ∑ M ∈ range 16, if M &&& S = S then d M I else 0

/-- A law summed over the masks containing `S`. -/
def zL (L : Law) (S : ℕ) (s : Bool) : ℚ≥0 := ∑ M ∈ range 16, if M &&& S = S then L M s else 0

/-- A law at `S` as a polynomial in the survivor count. -/
noncomputable def lawPoly (L : Law) (S : ℕ) : ℚ≥0[X] := C (zL L S false) + C (zL L S true) * X

theorem land_sub : ∀ m < 16, ∀ h < 16, ∀ S < 16, (m &&& h &&& S = S ↔ m &&& S = S ∧ h &&& S = S) := by
  decide +kernel

theorem sub_trans : ∀ m < 16, ∀ S < 16, ∀ A < 16, S &&& A = A → m &&& S = S → m &&& A = A := by
  decide +kernel

theorem land_lt : ∀ m < 16, ∀ h < 16, m &&& h < 16 := by decide +kernel

theorem full_sub : ∀ S < 16, 15 &&& S = S := by decide +kernel

/-- Multiplying by a linear polynomial. -/
theorem coeff_mul_lin (Q : ℚ≥0[X]) (a b : ℚ≥0) (I : ℕ) :
    (Q * (C a + C b * X)).coeff I = Q.coeff I * a + (if I = 0 then 0 else Q.coeff (I - 1) * b) := by
  rw [mul_add, coeff_add, coeff_mul_C, ← mul_assoc]
  cases I with
  | zero => simp
  | succ n => simp [coeff_mul_X, coeff_mul_C]

/-- **The superset sum turns `push` into a product.** -/
theorem push_zeta (L : Law) (avoid : ℕ) (r : ℚ≥0) (src : Dist) (S : ℕ) (hS : S < 16) (ha : avoid < 16)
    (hSa : S &&& avoid = avoid) (I : ℕ) :
    zD (push L avoid r src) S I
      = (zD src S I * zL L S false + (if I = 0 then 0 else zD src S (I - 1) * zL L S true)) * r := by
  -- both sides equal the sum over `m, h ⊇ S`
  have lhs : zD (push L avoid r src) S I = ∑ m ∈ range 16, ∑ h ∈ range 16, ∑ s : Bool,
      if m &&& S = S ∧ h &&& S = S ∧ s.toNat ≤ I then src m (I - s.toNat) * (L h s * r) else 0 := by
    unfold zD push
    have e1 : ∀ M ∈ range 16, (if M &&& S = S then ∑ m ∈ range 16, ∑ h ∈ range 16, ∑ s : Bool,
        (if m &&& avoid = avoid ∧ h &&& avoid = avoid ∧ m &&& h = M ∧ s.toNat ≤ I
          then src m (I - s.toNat) * (L h s * r) else 0) else 0)
        = ∑ m ∈ range 16, ∑ h ∈ range 16, ∑ s : Bool, if M &&& S = S then
          (if m &&& avoid = avoid ∧ h &&& avoid = avoid ∧ m &&& h = M ∧ s.toNat ≤ I
            then src m (I - s.toNat) * (L h s * r) else 0) else 0 := by
      intro M _
      split_ifs <;> simp
    rw [sum_congr rfl e1, sum_comm]
    refine sum_congr rfl fun m hm => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h hh => ?_
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    have hm' := mem_range.mp hm
    have hh' := mem_range.mp hh
    by_cases hc : m &&& S = S ∧ h &&& S = S ∧ s.toNat ≤ I
    · obtain ⟨h1, h2, h3⟩ := hc
      have hmh : m &&& h &&& S = S := (land_sub m hm' h hh' S hS).mpr ⟨h1, h2⟩
      have a1 := sub_trans m hm' S hS avoid ha hSa h1
      have a2 := sub_trans h hh' S hS avoid ha hSa h2
      rw [sum_eq_single (m &&& h)]
      · simp [hmh, a1, a2, h1, h2, h3]
      · intro M _ hM
        have : ¬ (m &&& h = M) := fun e => hM e.symm
        simp [this]
      · intro hn
        exact absurd (mem_range.mpr (land_lt m hm' h hh')) hn
    · rw [if_neg hc]
      refine sum_eq_zero fun M _ => ?_
      split_ifs with h1 h2
      · exfalso
        obtain ⟨_, _, he, h3⟩ := h2
        subst he
        exact hc ⟨((land_sub m hm' h hh' S hS).mp h1).1, ((land_sub m hm' h hh' S hS).mp h1).2, h3⟩
      · rfl
      · rfl
  rw [lhs]
  have hs : ∀ m h, (∑ s : Bool, if m &&& S = S ∧ h &&& S = S ∧ s.toNat ≤ I
        then src m (I - s.toNat) * (L h s * r) else 0)
      = (if m &&& S = S then src m I else 0) * (if h &&& S = S then L h false else 0) * r
        + (if I = 0 then 0 else
            (if m &&& S = S then src m (I - 1) else 0) * (if h &&& S = S then L h true else 0) * r) := by
    intro m h
    rw [Fintype.sum_bool]
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.sub_zero]
    by_cases hm : m &&& S = S <;> by_cases hh : h &&& S = S <;> by_cases hI : I = 0 <;>
      simp [hm, hh, hI, Nat.one_le_iff_ne_zero] <;> ring
  rw [sum_congr rfl fun m _ => sum_congr rfl fun h _ => hs m h]
  unfold zD zL
  simp only [sum_add_distrib]
  by_cases hI : I = 0
  · simp only [hI, ↓reduceIte, sum_const_zero, add_zero, sum_mul]
    exact sum_congr rfl fun m _ => by rw [mul_sum, sum_mul]
  · simp only [hI, ↓reduceIte, sum_mul, add_mul]
    congr 1 <;> exact sum_congr rfl fun m _ => by rw [mul_sum, sum_mul]

/-- **Closed form of the incoming centers.** -/
theorem start_zeta (p : ℕ → ℚ≥0) (fee : ℚ≥0) (avoid S : ℕ) (hS : S < 16) (ha : avoid < 16)
    (hSa : S &&& avoid = avoid) (k I : ℕ) :
    zD (start p fee avoid k) S I = (C fee * lawPoly (live p 0) S ^ k).coeff I := by
  induction k generalizing I with
  | zero =>
    simp only [start, pow_zero, mul_one, coeff_C]
    unfold zD
    rw [sum_eq_single 15]
    · by_cases h : I = 0 <;> simp [h, full_sub S hS, center]
    · intro M _ hM
      simp [hM, center]
    · intro h; exact absurd (mem_range.mpr (by norm_num)) h
  | succ k ih =>
    rw [start, push_zeta _ _ _ _ S hS ha hSa, pow_succ, ← mul_assoc, lawPoly, coeff_mul_lin, ih, mul_one]
    split_ifs
    · rfl
    · rw [ih]; rfl

/-- A `push` step on a distribution whose superset sums are the coefficients of `Q` times `c`. -/
theorem push_poly (L : Law) (avoid : ℕ) (r : ℚ≥0) (src : Dist) (S : ℕ) (hS : S < 16) (ha : avoid < 16)
    (hSa : S &&& avoid = avoid) (Q : ℚ≥0[X]) (c : ℚ≥0) (h : ∀ I, zD src S I = Q.coeff I * c) (I : ℕ) :
    zD (push L avoid r src) S I = (Q * lawPoly L S).coeff I * (c * r) := by
  rw [push_zeta L avoid r src S hS ha hSa, lawPoly, coeff_mul_lin]
  split_ifs
  · rw [h]; ring
  · rw [h, h]; ring

theorem zD_add (f g : Dist) (S I : ℕ) : zD (fun M I => f M I + g M I) S I = zD f S I + zD g S I := by
  unfold zD
  rw [← sum_add_distrib]
  exact sum_congr rfl fun M _ => by split_ifs <;> simp

/-- The fresh law splits into the slots after a recorded failure and the others. -/
theorem zL_split (p : ℕ → ℚ≥0) (avoid S : ℕ) (s : Bool) :
    zL (freshOn p fun _ => true) S s
      = zL (freshOn p (after avoid)) S s + zL (freshOn p fun j => !after avoid j) S s := by
  unfold zL freshOn
  rw [← sum_add_distrib]
  refine sum_congr rfl fun M _ => ?_
  split_ifs
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rcases h : after avoid j <;> simp [h]
  · simp

theorem inv_fact_succ (n : ℕ) :
    ((n + 1).factorial : ℚ≥0)⁻¹ = (n.factorial : ℚ≥0)⁻¹ * (n + 1 : ℚ≥0)⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
  push_cast
  ring

/-- **Closed form of the good component** after `n` fresh labels. -/
theorem good_zeta (p : ℕ → ℚ≥0) (fee : ℚ≥0) (avoid S : ℕ) (hS : S < 16) (ha : avoid < 16)
    (hSa : S &&& avoid = avoid) (k n I : ℕ) :
    zD (tensorPair p fee avoid k n).2 S I
      = (C fee * lawPoly (live p 0) S ^ k * lawPoly (freshOn p fun j => !after avoid j) S ^ n).coeff I
        * (n.factorial : ℚ≥0)⁻¹ := by
  induction n generalizing I with
  | zero =>
    simp only [tensorPair, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, inv_one]
    exact start_zeta p fee avoid S hS ha hSa k I
  | succ n ih =>
    simp only [tensorPair]
    rw [push_poly _ _ _ _ S hS ha hSa _ _ ih, pow_succ, inv_fact_succ]
    simp only [mul_assoc]

/-- **Closed form of both components together** after `n` fresh labels. -/
theorem total_zeta (p : ℕ → ℚ≥0) (fee : ℚ≥0) (avoid S : ℕ) (hS : S < 16) (ha : avoid < 16)
    (hSa : S &&& avoid = avoid) (k n I : ℕ) :
    zD (tensorPair p fee avoid k n).1 S I + zD (tensorPair p fee avoid k n).2 S I
      = (C fee * lawPoly (live p 0) S ^ k * lawPoly (freshOn p fun _ => true) S ^ n).coeff I
        * (n.factorial : ℚ≥0)⁻¹ := by
  induction n generalizing I with
  | zero =>
    simp only [tensorPair, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, inv_one]
    rw [start_zeta p fee avoid S hS ha hSa k I]
    simp [zD]
  | succ n ih =>
    simp only [tensorPair]
    rw [zD_add, push_zeta _ _ _ _ S hS ha hSa, push_zeta _ _ _ _ S hS ha hSa,
      push_zeta _ _ _ _ S hS ha hSa, inv_fact_succ]
    generalize hT : C fee * lawPoly (live p 0) S ^ k * lawPoly (freshOn p fun _ => true) S ^ n = T at ih
    rw [show C fee * lawPoly (live p 0) S ^ k * lawPoly (freshOn p fun _ => true) S ^ (n + 1)
        = T * lawPoly (freshOn p fun _ => true) S by rw [← hT]; ring, lawPoly, coeff_mul_lin,
      zL_split p avoid S false, zL_split p avoid S true]
    set z := tensorPair p fee avoid k n
    set b0 := zL (freshOn p (after avoid)) S false
    set g0 := zL (freshOn p fun j => !after avoid j) S false
    set b1 := zL (freshOn p (after avoid)) S true
    set g1 := zL (freshOn p fun j => !after avoid j) S true
    set r : ℚ≥0 := (n + 1 : ℚ≥0)⁻¹
    split_ifs
    · calc _ = (zD z.1 S I + zD z.2 S I) * ((b0 + g0) * r) := by ring
        _ = _ := by rw [ih]; ring
    · calc _ = (zD z.1 S I + zD z.2 S I) * ((b0 + g0) * r)
            + (zD z.1 S (I - 1) + zD z.2 S (I - 1)) * ((b1 + g1) * r) := by ring
        _ = _ := by rw [ih, ih]; ring

/-! ### Back from superset sums to masks -/

/-- The number of set bits of a four-bit mask. -/
def pc (n : ℕ) : ℕ := n % 2 + n / 2 % 2 + n / 4 % 2 + n / 8 % 2

/-- The Möbius coefficient of the subset order on four-bit masks. -/
def mob (M S : ℕ) : ℤ := if S &&& M = M then (-1) ^ (pc S + pc M) else 0

theorem mob_inv : ∀ M < 16, ∀ T < 16,
    (∑ S ∈ range 16, if T &&& S = S then mob M S else 0) = if T = M then 1 else 0 := by
  decide +kernel

/-- **Inversion.**  A distribution on four-bit masks is a signed sum of its superset sums. -/
theorem mobius (d : Dist) (M I : ℕ) (hM : M < 16) :
    ((d M I : ℚ≥0) : ℚ) = ∑ S ∈ range 16, (mob M S : ℚ) * ((zD d S I : ℚ≥0) : ℚ) := by
  unfold zD
  simp only [NNRat.cast_sum, mul_sum]
  rw [sum_comm]
  have : ∀ T ∈ range 16, (∑ S ∈ range 16, (mob M S : ℚ) * ((if T &&& S = S then d T I else 0 : ℚ≥0) : ℚ))
      = ((d T I : ℚ≥0) : ℚ) * (if T = M then 1 else 0) := by
    intro T hT
    have h := congrArg (fun z : ℤ => (z : ℚ)) (mob_inv M hM T (mem_range.mp hT))
    simp only [Int.cast_sum, apply_ite (fun z : ℤ => (z : ℚ)), Int.cast_zero, Int.cast_one] at h
    rw [← h, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    split_ifs <;> simp [mul_comm]
  rw [sum_congr rfl this]
  simp [hM]

theorem sub_low : ∀ M < 16, ∀ S < 16, S &&& M = M → S &&& (M % 8) = M % 8 := by decide +kernel

/-- **The word table in closed form.**  Each entry of `tensor` is a signed sum, over the masks `S`
containing `M`, of the coefficient of `y^i` in `fee (a₀ + a₁ y)^k (b₀ + b₁ y)^n / n!`. -/
theorem tensor_closed (p : ℕ → ℚ≥0) (fee : ℚ≥0) (good : Bool) (M k n i : ℕ) (hM : M < 16) :
    ((tensor p fee good M k n i : ℚ≥0) : ℚ) = ∑ S ∈ range 16, (mob M S : ℚ) *
      (if good then
        (((C fee * lawPoly (live p 0) S ^ k * lawPoly (freshOn p fun j => !after (M % 8) j) S ^ n).coeff i
          * (n.factorial : ℚ≥0)⁻¹ : ℚ≥0) : ℚ)
      else
        (((C fee * lawPoly (live p 0) S ^ k * lawPoly (freshOn p fun _ => true) S ^ n).coeff i
          * (n.factorial : ℚ≥0)⁻¹ : ℚ≥0) : ℚ)
        - (((C fee * lawPoly (live p 0) S ^ k * lawPoly (freshOn p fun j => !after (M % 8) j) S ^ n).coeff i
          * (n.factorial : ℚ≥0)⁻¹ : ℚ≥0) : ℚ)) := by
  unfold tensor
  have ha : M % 8 < 16 := by omega
  cases good
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mobius _ M i hM]
    refine sum_congr rfl fun S hS => ?_
    by_cases hSM : S &&& M = M
    · have hSa := sub_low M hM S (mem_range.mp hS) hSM
      rw [← total_zeta p fee (M % 8) S (mem_range.mp hS) ha hSa k n i,
        ← good_zeta p fee (M % 8) S (mem_range.mp hS) ha hSa k n i]
      push_cast
      ring
    · simp [mob, hSM]
  · simp only [↓reduceIte]
    rw [mobius _ M i hM]
    refine sum_congr rfl fun S hS => ?_
    by_cases hSM : S &&& M = M
    · have hSa := sub_low M hM S (mem_range.mp hS) hSM
      rw [← good_zeta p fee (M % 8) S (mem_range.mp hS) ha hSa k n i]
    · simp [mob, hSM]

#print axioms push_zeta
#print axioms tensor_closed

end Uniform2754.IncompleteWordZeta
