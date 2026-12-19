import Uniform2754HighSourceOrderedEventOrdXiInd
import Uniform2754HighSourceOrderedEventOrdRunPot
/-!
The slice potential (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`slicePot Lam kap Xi S ρ runs = xiW Xi S ρ * listPot Lam kap runs`: the root-facing factor (once, if `S` meets `ρ`) times the product of the run potentials.
`slicePot_nonneg`, `slicePot_mono_Xi`, `slicePot_mono_kap`, `slicePot_empty` (no runs, empty slice: `1`), `slicePot_le` (`≤ Xi * listPot`), `slicePot_ge` (`listPot ≤ slicePot`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def slicePot (Lam kap Xi : ℝ) (S : Finset Site) (ρ : Finset (ZMod 2049)) (runs : List ℕ) : ℝ :=
  xiW Xi S ρ * listPot Lam kap runs

theorem slicePot_nonneg {Lam kap Xi : ℝ} (hL : 0 ≤ Lam) (hk : 0 ≤ kap) (hXi : 1 ≤ Xi)
    (S : Finset Site) (ρ : Finset (ZMod 2049)) (runs : List ℕ) : 0 ≤ slicePot Lam kap Xi S ρ runs :=
  mul_nonneg (zero_le_one.trans (one_le_xiW hXi S ρ)) (listPot_nonneg hL hk runs)

theorem slicePot_ge {Lam kap Xi : ℝ} (hL : 0 ≤ Lam) (hk : 0 ≤ kap) (hXi : 1 ≤ Xi)
    (S : Finset Site) (ρ : Finset (ZMod 2049)) (runs : List ℕ) :
    listPot Lam kap runs ≤ slicePot Lam kap Xi S ρ runs := by
  unfold slicePot
  have h := listPot_nonneg hL hk runs
  nlinarith [one_le_xiW hXi S ρ]

theorem slicePot_le {Lam kap Xi : ℝ} (hL : 0 ≤ Lam) (hk : 0 ≤ kap) (hXi : 1 ≤ Xi)
    (S : Finset Site) (ρ : Finset (ZMod 2049)) (runs : List ℕ) :
    slicePot Lam kap Xi S ρ runs ≤ Xi * listPot Lam kap runs := by
  unfold slicePot
  exact mul_le_mul_of_nonneg_right (xiW_le_Xi hXi S ρ) (listPot_nonneg hL hk runs)

theorem slicePot_empty (Lam kap Xi : ℝ) (ρ : Finset (ZMod 2049)) :
    slicePot Lam kap Xi ∅ ρ [] = 1 := by
  simp [slicePot, xiW_empty, listPot]

theorem slicePot_mono_kap {Lam k1 k2 Xi : ℝ} (hL : 0 ≤ Lam) (hk1 : 0 ≤ k1) (h : k1 ≤ k2) (hXi : 1 ≤ Xi)
    (S : Finset Site) (ρ : Finset (ZMod 2049)) (runs : List ℕ) :
    slicePot Lam k1 Xi S ρ runs ≤ slicePot Lam k2 Xi S ρ runs := by
  unfold slicePot
  exact mul_le_mul_of_nonneg_left (listPot_mono_kap hL hk1 h runs) (zero_le_one.trans (one_le_xiW hXi S ρ))

theorem slicePot_mono_Xi {Lam kap X1 X2 : ℝ} (hL : 0 ≤ Lam) (hk : 0 ≤ kap) (h1 : 1 ≤ X1) (h : X1 ≤ X2)
    (S : Finset Site) (ρ : Finset (ZMod 2049)) (runs : List ℕ) :
    slicePot Lam kap X1 S ρ runs ≤ slicePot Lam kap X2 S ρ runs := by
  unfold slicePot xiW
  refine mul_le_mul_of_nonneg_right ?_ (listPot_nonneg hL hk runs)
  exact pow_le_pow_left₀ (zero_le_one.trans h1) h _

#print axioms slicePot_nonneg
#print axioms slicePot_ge
#print axioms slicePot_le
#print axioms slicePot_empty
#print axioms slicePot_mono_kap
#print axioms slicePot_mono_Xi
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
