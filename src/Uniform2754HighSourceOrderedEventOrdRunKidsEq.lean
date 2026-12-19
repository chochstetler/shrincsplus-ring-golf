import Uniform2754HighSourceOrderedEventOrdAvail
/-!
The kids of a run are exactly one interval (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names, imports only OrdAvail.

`avRun_kids_eq` : for `1 <= l` the kids of the run `avIvl x l ∪ avIvl (sh x) l` are EXACTLY the interval `avIvl z (2 l + 1)`, `z = 2 x - 1` (OrdAvail `avRun_kids` has only `⊆`).
`avRun_kids_card` : so the kids of a run have exactly `2 l + 1` sites for `1 <= l <= 1024` (offset `0` comes from the antipode copy, offsets `2 i + b + 1` from the plain copy).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem avRun_kids_eq (x : Site) {l : ℕ} (hl : 1 ≤ l) :
    kids (avIvl x l ∪ avIvl (sh x) l) =
      avIvl ⟨(2 * x.val + 2048) % 2049, Nat.mod_lt _ (by norm_num)⟩ (2 * l + 1) := by
  apply Finset.Subset.antisymm (avRun_kids x l)
  intro c hc
  obtain ⟨k, hk, hcv⟩ := mem_avIvl.1 hc
  have hs : (sh x).val = (x.val + 1024) % 2049 := rfl
  have hx := x.isLt
  have hcase : k = 0 ∨ (∃ m, m < l ∧ k = 2 * m + 1) ∨ (∃ m, m < l ∧ k = 2 * m + 2) := by
    rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
    · by_cases h0 : m = 0
      · left; omega
      · right; right; exact ⟨m - 1, by omega, by omega⟩
    · right; left; exact ⟨m, by omega, hm⟩
  rcases hcase with h0 | ⟨m, hm, hk1⟩ | ⟨m, hm, hk1⟩
  · -- offset 0: the antipode copy, index 0, bit false
    let y : Site := ⟨((sh x).val + 0) % 2049, Nat.mod_lt _ (by norm_num)⟩
    refine (mem_kids _ _).2 ⟨y, Finset.mem_union_right _ (mem_avIvl.2 ⟨0, by omega, rfl⟩), false, ?_⟩
    apply Fin.ext
    show (2 * y.val + (false : Bool).toNat) % 2049 = c.val
    show (2 * (((sh x).val + 0) % 2049) + (false : Bool).toNat) % 2049 = c.val
    rw [hcv, h0]
    simp only [Bool.toNat_false]
    omega
  · -- odd offset 2 m + 1: the plain copy, index m, bit false
    let y : Site := ⟨(x.val + m) % 2049, Nat.mod_lt _ (by norm_num)⟩
    refine (mem_kids _ _).2 ⟨y, Finset.mem_union_left _ (mem_avIvl.2 ⟨m, hm, rfl⟩), false, ?_⟩
    apply Fin.ext
    show (2 * ((x.val + m) % 2049) + (false : Bool).toNat) % 2049 = c.val
    rw [hcv, hk1]
    simp only [Bool.toNat_false]
    omega
  · -- even offset 2 m + 2: the plain copy, index m, bit true
    let y : Site := ⟨(x.val + m) % 2049, Nat.mod_lt _ (by norm_num)⟩
    refine (mem_kids _ _).2 ⟨y, Finset.mem_union_left _ (mem_avIvl.2 ⟨m, hm, rfl⟩), true, ?_⟩
    apply Fin.ext
    show (2 * ((x.val + m) % 2049) + (true : Bool).toNat) % 2049 = c.val
    rw [hcv, hk1]
    simp only [Bool.toNat_true]
    omega

theorem avRun_kids_card (x : Site) {l : ℕ} (hl : 1 ≤ l) (hl2 : l ≤ 1024) :
    (kids (avIvl x l ∪ avIvl (sh x) l)).card = 2 * l + 1 := by
  rw [avRun_kids_eq x hl]
  unfold avIvl
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have h := congrArg Fin.val hij
  simp only at h
  have := Nat.mod_lt (2 * x.val + 2048) (show 0 < 2049 by norm_num)
  omega

#print axioms avRun_kids_eq
#print axioms avRun_kids_card
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
