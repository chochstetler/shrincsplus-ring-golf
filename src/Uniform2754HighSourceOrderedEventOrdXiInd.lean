import Uniform2754HighSourceOrderedEventOrdMeetWindow
import Uniform2754HighSourceOrderedEventOrdMeetAlg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
The root-facing factor as a number (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`xiInd S ρ : ℕ` is `1` if `Meet S ρ` and `0` otherwise; `xiW Xi S ρ : ℝ = Xi ^ xiInd S ρ`.
`xiInd_union_set`   : `xiInd (S ∪ T) ρ = max (xiInd S ρ) (xiInd T ρ)`.
`xiInd_mono_set`    : `S ⊆ T` gives `xiInd S ρ ≤ xiInd T ρ`.
`xiW_le_of_subset`  : for `1 ≤ Xi`, `S ⊆ T` gives `xiW Xi S ρ ≤ xiW Xi T ρ`.
`xiW_empty`, `one_le_xiW`, `xiW_le_Xi` : the empty slice has weight 1, and `1 ≤ xiW ≤ Xi` when `1 ≤ Xi`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def xiInd (S : Finset Site) (ρ : Finset (ZMod 2049)) : ℕ := if Meet S ρ then 1 else 0

def xiW (Xi : ℝ) (S : Finset Site) (ρ : Finset (ZMod 2049)) : ℝ := Xi ^ xiInd S ρ

theorem xiInd_union_set (S T : Finset Site) (ρ : Finset (ZMod 2049)) :
    xiInd (S ∪ T) ρ = max (xiInd S ρ) (xiInd T ρ) := by
  unfold xiInd
  by_cases h1 : Meet S ρ <;> by_cases h2 : Meet T ρ <;>
    simp [h1, h2, meet_union_set]

theorem xiInd_mono_set {S T : Finset Site} (ρ : Finset (ZMod 2049)) (h : S ⊆ T) :
    xiInd S ρ ≤ xiInd T ρ := by
  unfold xiInd
  by_cases h1 : Meet S ρ
  · have h2 : Meet T ρ := meet_mono_set h h1
    simp [h1, h2]
  · simp [h1]

theorem xiW_le_of_subset {Xi : ℝ} (hXi : 1 ≤ Xi) {S T : Finset Site} (ρ : Finset (ZMod 2049)) (h : S ⊆ T) :
    xiW Xi S ρ ≤ xiW Xi T ρ := by
  unfold xiW
  exact pow_le_pow_right₀ hXi (xiInd_mono_set ρ h)

theorem xiW_empty (Xi : ℝ) (ρ : Finset (ZMod 2049)) : xiW Xi ∅ ρ = 1 := by
  unfold xiW xiInd
  simp [not_meet_of_empty_set]

theorem one_le_xiW {Xi : ℝ} (hXi : 1 ≤ Xi) (S : Finset Site) (ρ : Finset (ZMod 2049)) : 1 ≤ xiW Xi S ρ := by
  unfold xiW
  exact one_le_pow₀ hXi

theorem xiW_le_Xi {Xi : ℝ} (hXi : 1 ≤ Xi) (S : Finset Site) (ρ : Finset (ZMod 2049)) : xiW Xi S ρ ≤ Xi := by
  unfold xiW xiInd
  by_cases h : Meet S ρ <;> simp [h] <;> linarith

#print axioms xiInd_union_set
#print axioms xiW_le_of_subset
#print axioms xiW_empty
#print axioms one_le_xiW
#print axioms xiW_le_Xi
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
