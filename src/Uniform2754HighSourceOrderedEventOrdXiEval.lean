import Uniform2754HighSourceOrderedEventOrdSliceSub
/-!
Case evaluation of the root-facing factor (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`xiW_of_meet` : `Meet S ρ` gives `xiW Xi S ρ = Xi`.   `xiW_of_not_meet` : `¬ Meet S ρ` gives `xiW Xi S ρ = 1`.
`slicePot_of_meet`, `slicePot_of_not_meet` : the same for `slicePot` (`Xi * listPot` or `listPot`).
`xiW_cancel` : if `S` meets `ρ` and `S'` meets `ρ'`, then `xiW Xi S' ρ' = xiW Xi S ρ` (both are `Xi`): the two root factors cancel in the case both windows are met.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem xiW_of_meet (Xi : ℝ) {S : Finset Site} {ρ : Finset (ZMod 2049)} (h : Meet S ρ) : xiW Xi S ρ = Xi := by
  unfold xiW xiInd
  simp [h]

theorem xiW_of_not_meet (Xi : ℝ) {S : Finset Site} {ρ : Finset (ZMod 2049)} (h : ¬ Meet S ρ) : xiW Xi S ρ = 1 := by
  unfold xiW xiInd
  simp [h]

theorem slicePot_of_meet (Lam kap Xi : ℝ) {S : Finset Site} {ρ : Finset (ZMod 2049)} (l : List ℕ) (h : Meet S ρ) :
    slicePot Lam kap Xi S ρ l = Xi * listPot Lam kap l := by
  unfold slicePot
  rw [xiW_of_meet Xi h]

theorem slicePot_of_not_meet (Lam kap Xi : ℝ) {S : Finset Site} {ρ : Finset (ZMod 2049)} (l : List ℕ) (h : ¬ Meet S ρ) :
    slicePot Lam kap Xi S ρ l = listPot Lam kap l := by
  unfold slicePot
  rw [xiW_of_not_meet Xi h, one_mul]

theorem xiW_cancel (Xi : ℝ) {S S' : Finset Site} {ρ ρ' : Finset (ZMod 2049)} (h : Meet S ρ) (h' : Meet S' ρ') :
    xiW Xi S' ρ' = xiW Xi S ρ := by
  rw [xiW_of_meet Xi h, xiW_of_meet Xi h']

#print axioms xiW_of_meet
#print axioms xiW_of_not_meet
#print axioms slicePot_of_meet
#print axioms slicePot_of_not_meet
#print axioms xiW_cancel
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
