import Uniform2754HighSourceOrderedEventOrdSliceSub
/-!
Monotonicity of the root-facing factor in the region (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`xiInd_mono_region`        : `A ⊆ B` gives `xiInd S A ≤ xiInd S B`.
`xiW_le_of_region_subset`  : for `1 ≤ Xi`, `A ⊆ B` gives `xiW Xi S A ≤ xiW Xi S B`.
`slicePot_le_of_region`    : for `1 ≤ Xi`, `A ⊆ B` gives `slicePot Lam kap Xi S A l ≤ slicePot Lam kap Xi S B l`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem xiInd_mono_region (S : Finset Site) {A B : Finset (ZMod 2049)} (h : A ⊆ B) :
    xiInd S A ≤ xiInd S B := by
  unfold xiInd
  by_cases h1 : Meet S A
  · have h2 : Meet S B := meet_mono_region h h1
    simp [h1, h2]
  · simp [h1]

theorem xiW_le_of_region_subset {Xi : ℝ} (hXi : 1 ≤ Xi) (S : Finset Site) {A B : Finset (ZMod 2049)}
    (h : A ⊆ B) : xiW Xi S A ≤ xiW Xi S B := by
  unfold xiW
  exact pow_le_pow_right₀ hXi (xiInd_mono_region S h)

theorem slicePot_le_of_region {Lam kap Xi : ℝ} (hL : 1 ≤ Lam) (hk : 1 ≤ kap) (hXi : 1 ≤ Xi)
    (S : Finset Site) {A B : Finset (ZMod 2049)} (l : List ℕ) (h : A ⊆ B) :
    slicePot Lam kap Xi S A l ≤ slicePot Lam kap Xi S B l := by
  unfold slicePot
  exact mul_le_mul_of_nonneg_right (xiW_le_of_region_subset hXi S h)
    (listPot_nonneg (zero_le_one.trans hL) (zero_le_one.trans hk) l)

#print axioms xiInd_mono_region
#print axioms xiW_le_of_region_subset
#print axioms slicePot_le_of_region
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
