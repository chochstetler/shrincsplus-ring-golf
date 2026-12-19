import Uniform2754HighSourceOrderedEventOrdMeetPar
/-!
Sizes of the parent regions (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`par_card`  : `(Par ρ).card <= 2 * ρ.card` (two parents per value).
`parN_card` : `(ParN k ρ).card <= 2^k * ρ.card`: the level-`k` region of a region `ρ` has at most `2^k |ρ|` values (for the root-facing window `|A| = 4` at most `4 * 2^k`; the windows of `desc_parent_windows` have at most `3 * 2^k` sites).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem par_card (ρ : Finset (ZMod 2049)) : (Par ρ).card ≤ 2 * ρ.card := by
  unfold Par
  have h1 := Finset.card_union_le (ρ.image (fun c => 1025 * c)) (ρ.image (fun c => 1025 * c + 1))
  have h2 : (ρ.image (fun c => 1025 * c)).card ≤ ρ.card := Finset.card_image_le
  have h3 : (ρ.image (fun c => 1025 * c + 1)).card ≤ ρ.card := Finset.card_image_le
  omega

theorem parN_card (k : ℕ) : ∀ ρ : Finset (ZMod 2049), (ParN k ρ).card ≤ 2 ^ k * ρ.card := by
  induction k with
  | zero => intro ρ; simp [ParN]
  | succ k ih =>
    intro ρ
    have h1 := ih (Par ρ)
    have h2 := par_card ρ
    have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    show (ParN k (Par ρ)).card ≤ 2 ^ (k + 1) * ρ.card
    rw [h3]
    calc (ParN k (Par ρ)).card ≤ 2 ^ k * (Par ρ).card := h1
      _ ≤ 2 ^ k * (2 * ρ.card) := Nat.mul_le_mul_left _ h2
      _ = 2 * 2 ^ k * ρ.card := by ring

#print axioms par_card
#print axioms parN_card
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
