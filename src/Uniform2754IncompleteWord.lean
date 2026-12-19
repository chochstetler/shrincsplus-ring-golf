import Mathlib.Data.NNRat.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.NNRat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
/-!
The one-word law of the Incomplete (gap) suffix, in closed form (judeallred-f1, CH40b).

This is the arrival and thinning data of one four-slot rank word, as `pack_join_round_rank.cpp`
computes it for the suffix replay of the incomplete interior charge.  Everything here is a closed
form in the block parameters: the comparison law `p` of the word (sixteen numbers, the weight of
each failure mask against an independent word) and its mass `fee`.  Nothing here is data.

* A label is described by a `Law`: the failure mask it leaves (bit `j` set when slot `j` still
  fails after this label) and whether it is a center at the end of the word.
* `live p start` is the law of a label that is centered from slot `start`: it stays through slots
  `start .. d-1` on fair bits, departs at `d` (covering that slot by its visit to the sibling) or
  survives the word (`d = 4`).  `live_mass`: its total weight is the mass of `p`.
* `fresh p j` is the law of a fresh activation at slot `j`: a visit, a send, or an entry to the
  center, each on one fair bit.  `fresh_mass`: its total weight is `1/2 + mass p`.
* `push` intersects masks and adds survivors; `tensor` is the word table
  `W[flag][mask][k][n][survivors]` for `k` incoming centers and `n` fresh labels with divisor `n!`,
  on masks containing `avoid`, with the flag of the good subpopulation (no fresh activation at a
  slot following one of the first three failures).

The definitions transcribe the C++ recursion in exact arithmetic over `ℚ≥0`; the C++ evaluates the
same sums in upward binary64.  No statement here links the two numerically.
-/
namespace Uniform2754.IncompleteWord

open Finset

/-- The law of one label over one word: failure mask and survive bit to weight. -/
abbrev Law := ℕ → Bool → ℚ≥0

/-- A sub-distribution over (intersected failure mask, number of surviving centers). -/
abbrev Dist := ℕ → ℕ → ℚ≥0

/-- The failure mask left by a label centered from slot `start` that leaves at `d` (`d = 4`: stays),
when its rank comparison against the target has mask `m`. -/
def liveMask (start d m : ℕ) : ℕ :=
  ∑ j ∈ range 4, if j < start ∨ d < j ∨ (j < d ∧ m.testBit j) then 2 ^ j else 0

/-- The number of fair direction bits spent by that label. -/
def liveLen (start d : ℕ) : ℕ := (if d < 4 then d + 1 else 4) - start

/-- The law of a label centered from slot `start` (`pack_join_round_rank.cpp:39-43`). -/
def live (p : ℕ → ℚ≥0) (start : ℕ) : Law := fun M s =>
  ∑ m ∈ range 16, ∑ d ∈ range 5,
    if start ≤ d ∧ liveMask start d m = M ∧ decide (d = 4) = s then p m * 2⁻¹ ^ liveLen start d else 0

/-- The mask of a send from slot `j`: it covers the slot unless the rank comparison fails there. -/
def sendMask (j m : ℕ) : ℕ := if m.testBit j then 15 else 15 ^^^ 2 ^ j

/-- The law of a fresh activation at slot `j`: visit, send, or enter the center
(`pack_join_round_rank.cpp:44-50`). -/
def fresh (p : ℕ → ℚ≥0) (j : ℕ) : Law := fun M s =>
  (if 15 ^^^ 2 ^ j = M ∧ false = s then 2⁻¹ else 0)
    + (∑ m ∈ range 16, if sendMask j m = M ∧ false = s then p m * 2⁻¹ else 0)
    + live p (j + 1) M s * 2⁻¹

/-- The total weight of a law. -/
def mass (L : Law) : ℚ≥0 := ∑ M ∈ range 16, ∑ s : Bool, L M s

theorem liveMask_lt (start d m : ℕ) : liveMask start d m < 16 := by
  unfold liveMask
  simp only [sum_range_succ, sum_range_zero]
  split_ifs <;> omega

theorem sendMask_lt (j : ℕ) (hj : j < 4) (m : ℕ) : sendMask j m < 16 := by
  unfold sendMask
  interval_cases j <;> split_ifs <;> decide

private theorem pick (f : ℕ) (g : Bool) (v : ℚ≥0) (hf : f < 16) :
    (∑ M ∈ range 16, ∑ s : Bool, if f = M ∧ g = s then v else 0) = v := by
  rw [sum_eq_single f]
  · cases g <;> simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (mem_range.mpr hf) h

private theorem pick' (c : Prop) [Decidable c] (f : ℕ) (g : Bool) (v : ℚ≥0) (hf : f < 16) :
    (∑ M ∈ range 16, ∑ s : Bool, if c ∧ f = M ∧ g = s then v else 0) = if c then v else 0 := by
  by_cases h : c
  · simpa [h] using pick f g v hf
  · simp [h]

private theorem geom (start : ℕ) (h : start ≤ 4) :
    (∑ d ∈ range 5, if start ≤ d then (2⁻¹ : ℚ≥0) ^ liveLen start d else 0) = 1 := by
  apply NNRat.coe_injective
  interval_cases start <;> simp [sum_range_succ, liveLen] <;> norm_num

/-- **Closed form.**  A centered label has a probability law up to the mass of `p`: whatever the
slot it is centered from, its outcomes sum to `∑ p`. -/
theorem live_mass (p : ℕ → ℚ≥0) (start : ℕ) (h : start ≤ 4) :
    mass (live p start) = ∑ m ∈ range 16, p m := by
  unfold mass live
  have swap : ∀ M ∈ range 16, (∑ s : Bool, ∑ m ∈ range 16, ∑ d ∈ range 5,
      if start ≤ d ∧ liveMask start d m = M ∧ decide (d = 4) = s then p m * 2⁻¹ ^ liveLen start d else 0)
      = ∑ m ∈ range 16, ∑ d ∈ range 5, ∑ s : Bool,
      if start ≤ d ∧ liveMask start d m = M ∧ decide (d = 4) = s then p m * 2⁻¹ ^ liveLen start d else 0 := by
    intro M _
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_comm
  rw [sum_congr rfl swap, sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  rw [sum_congr rfl fun d _ => pick' (start ≤ d) (liveMask start d m) (decide (d = 4)) _ (liveMask_lt start d m)]
  have : ∀ d ∈ range 5, (if start ≤ d then p m * 2⁻¹ ^ liveLen start d else 0)
      = p m * (if start ≤ d then (2⁻¹ : ℚ≥0) ^ liveLen start d else 0) := by
    intro d _
    split_ifs <;> simp
  rw [sum_congr rfl this, ← mul_sum, geom start h, mul_one]

/-- **Closed form.**  A fresh activation has total weight `1/2 + ∑ p`: the three actions (visit,
send, enter) are charged as a union, each on one fair bit. -/
theorem fresh_mass (p : ℕ → ℚ≥0) (j : ℕ) (hj : j < 4) :
    mass (fresh p j) = 2⁻¹ + ∑ m ∈ range 16, p m := by
  have hl := live_mass p (j + 1) (by omega)
  unfold mass at hl ⊢
  unfold fresh
  have h15 : 15 ^^^ 2 ^ j < 16 := by interval_cases j <;> decide
  simp only [sum_add_distrib]
  rw [pick _ _ _ h15]
  have swap : (∑ M ∈ range 16, ∑ s : Bool, ∑ m ∈ range 16,
      if sendMask j m = M ∧ false = s then p m * 2⁻¹ else 0)
      = ∑ m ∈ range 16, p m * 2⁻¹ := by
    have : ∀ M ∈ range 16, (∑ s : Bool, ∑ m ∈ range 16,
        if sendMask j m = M ∧ false = s then p m * 2⁻¹ else 0)
        = ∑ m ∈ range 16, ∑ s : Bool, if sendMask j m = M ∧ false = s then p m * 2⁻¹ else 0 :=
      fun M _ => sum_comm
    rw [sum_congr rfl this, sum_comm]
    exact sum_congr rfl fun m _ => pick _ _ _ (sendMask_lt j hj m)
  have inner : (∑ M ∈ range 16, ∑ s : Bool, live p (j + 1) M s * 2⁻¹)
      = (∑ m ∈ range 16, p m) * 2⁻¹ := by
    rw [← hl, sum_mul]
    exact sum_congr rfl fun M _ => (sum_mul _ _ _).symm
  rw [swap, inner, ← sum_mul]
  apply NNRat.coe_injective
  push_cast
  ring

/-! ### Composition over the labels of one word -/

/-- One more label: intersect its mask with the running mask and add its survive bit, on masks
containing `avoid`, with the ordering divisor `ratio` (`Law::push`, `pack_join_round_rank.cpp:20-29`). -/
def push (L : Law) (avoid : ℕ) (ratio : ℚ≥0) (src : Dist) : Dist := fun M I =>
  ∑ m ∈ range 16, ∑ h ∈ range 16, ∑ s : Bool,
    if m &&& avoid = avoid ∧ h &&& avoid = avoid ∧ m &&& h = M ∧ s.toNat ≤ I
    then src m (I - s.toNat) * (L h s * ratio) else 0

theorem push_mono (L : Law) (avoid : ℕ) (ratio : ℚ≥0) {src src' : Dist} (h : ∀ m i, src m i ≤ src' m i) (M I : ℕ) :
    push L avoid ratio src M I ≤ push L avoid ratio src' M I := by
  unfold push
  refine sum_le_sum fun m _ => sum_le_sum fun k _ => sum_le_sum fun s _ => ?_
  split_ifs
  · exact mul_le_mul' (h _ _) le_rfl
  · exact le_rfl

/-- No label yet: full failure mask, no survivor, the mass of the word. -/
def center (fee : ℚ≥0) : Dist := fun M I => if M = 15 ∧ I = 0 then fee else 0

/-- The `k` incoming centers of the word. -/
def start (p : ℕ → ℚ≥0) (fee : ℚ≥0) (avoid : ℕ) : ℕ → Dist
  | 0 => center fee
  | k + 1 => push (live p 0) avoid 1 (start p fee avoid k)

/-- Fresh activations at a slot selected by `sel`, as one law. -/
def freshOn (p : ℕ → ℚ≥0) (sel : ℕ → Bool) : Law := fun M s =>
  ∑ j ∈ range 4, if sel j then fresh p j M s else 0

/-- The slots following one of the failures recorded in `avoid` (its low three bits). -/
def after (avoid j : ℕ) : Bool := (2 * avoid).testBit j

/-- The pair (other, good) of distributions after `n` fresh labels on `k` centers
(`pack_join_round_rank.cpp:58-73`).  The good component has no fresh activation at a slot
following a recorded failure; the divisor `1/(n+1)` at each step is the ordering `n!`. -/
def tensorPair (p : ℕ → ℚ≥0) (fee : ℚ≥0) (avoid k : ℕ) : ℕ → Dist × Dist
  | 0 => (fun _ _ => 0, start p fee avoid k)
  | n + 1 =>
    let z := tensorPair p fee avoid k n
    let r : ℚ≥0 := (n + 1 : ℚ≥0)⁻¹
    (fun M I => push (freshOn p fun _ => true) avoid r z.1 M I + push (freshOn p (after avoid)) avoid r z.2 M I,
      push (freshOn p fun j => !after avoid j) avoid r z.2)

/-- The word table entry `W[good][mask][k][n][i]` of one rank word: the recorded failures are the
low three bits of the mask. -/
def tensor (p : ℕ → ℚ≥0) (fee : ℚ≥0) (good : Bool) (M k n i : ℕ) : ℚ≥0 :=
  let z := tensorPair p fee (M % 8) k n
  if good then z.2 M i else z.1 M i

/-- The word table of a block: the sum over the rank words of the block's law. -/
def table {ι : Type} (words : Finset ι) (p : ι → ℕ → ℚ≥0) (fee : ι → ℚ≥0) (good : Bool) (M k n i : ℕ) : ℚ≥0 :=
  ∑ w ∈ words, tensor (p w) (fee w) good M k n i

#print axioms live_mass
#print axioms fresh_mass
#print axioms push_mono

end Uniform2754.IncompleteWord
