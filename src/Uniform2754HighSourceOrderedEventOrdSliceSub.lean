import Uniform2754HighSourceOrderedEventOrdSlicePot
import Uniform2754HighSourceOrderedEventOrdListPotSub
/-!
The slice potential is monotone in the set of runs and in the covered slice (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`slicePot_le_of_sublist` : `1 ≤ Lam`, `1 ≤ kap`, `1 ≤ Xi`, `l1 <+ l2` give `slicePot Lam kap Xi S ρ l1 ≤ slicePot Lam kap Xi S ρ l2`.
`slicePot_le_of_subset`  : `S ⊆ T` gives `slicePot Lam kap Xi S ρ l ≤ slicePot Lam kap Xi T ρ l`.
`slicePot_mono`          : both at once.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem slicePot_le_of_sublist {Lam kap Xi : ℝ} (hL : 1 ≤ Lam) (hk : 1 ≤ kap) (hXi : 1 ≤ Xi)
    (S : Finset Site) (ρ : Finset (ZMod 2049)) {l1 l2 : List ℕ} (h : List.Sublist l1 l2) :
    slicePot Lam kap Xi S ρ l1 ≤ slicePot Lam kap Xi S ρ l2 := by
  unfold slicePot
  exact mul_le_mul_of_nonneg_left (listPot_le_of_sublist hL hk h) (zero_le_one.trans (one_le_xiW hXi S ρ))

theorem slicePot_le_of_subset {Lam kap Xi : ℝ} (hL : 1 ≤ Lam) (hk : 1 ≤ kap) (hXi : 1 ≤ Xi)
    {S T : Finset Site} (ρ : Finset (ZMod 2049)) (l : List ℕ) (h : S ⊆ T) :
    slicePot Lam kap Xi S ρ l ≤ slicePot Lam kap Xi T ρ l := by
  unfold slicePot
  exact mul_le_mul_of_nonneg_right (xiW_le_of_subset hXi ρ h)
    (listPot_nonneg (zero_le_one.trans hL) (zero_le_one.trans hk) l)

theorem slicePot_mono {Lam kap Xi : ℝ} (hL : 1 ≤ Lam) (hk : 1 ≤ kap) (hXi : 1 ≤ Xi)
    {S T : Finset Site} (ρ : Finset (ZMod 2049)) {l1 l2 : List ℕ} (hS : S ⊆ T) (hl : List.Sublist l1 l2) :
    slicePot Lam kap Xi S ρ l1 ≤ slicePot Lam kap Xi T ρ l2 :=
  (slicePot_le_of_subset hL hk hXi ρ l1 hS).trans (slicePot_le_of_sublist hL hk hXi T ρ hl)

#print axioms slicePot_le_of_sublist
#print axioms slicePot_le_of_subset
#print axioms slicePot_mono
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
