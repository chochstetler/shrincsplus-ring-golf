import Uniform2754HighSourceOrderedEventOrdSlicePot
import Uniform2754HighSourceOrderedEventOrdListSlack
/-!
Per-site slack for the slice potential (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`slicePot_scale`       : `slicePot Lam (c * kap) Xi S ρ l = c ^ l.sum * slicePot Lam kap Xi S ρ l`.
`slicePot_le_of_slack` : `0 ≤ Lam`, `0 ≤ kap1`, `0 ≤ kap2`, `1 ≤ Xi`, `kap2 ≤ c * kap1` give
`slicePot Lam kap2 Xi S ρ l ≤ c ^ l.sum * slicePot Lam kap1 Xi S ρ l`: the table slack, factor `c` per occupied site, on the whole slice potential.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem slicePot_scale (Lam c kap Xi : ℝ) (S : Finset Site) (ρ : Finset (ZMod 2049)) (l : List ℕ) :
    slicePot Lam (c * kap) Xi S ρ l = c ^ l.sum * slicePot Lam kap Xi S ρ l := by
  unfold slicePot
  rw [listPot_scale]
  ring

theorem slicePot_le_of_slack {Lam kap1 kap2 c Xi : ℝ} (hL : 0 ≤ Lam) (hk1 : 0 ≤ kap1) (hk2 : 0 ≤ kap2)
    (hXi : 1 ≤ Xi) (h : kap2 ≤ c * kap1) (S : Finset Site) (ρ : Finset (ZMod 2049)) (l : List ℕ) :
    slicePot Lam kap2 Xi S ρ l ≤ c ^ l.sum * slicePot Lam kap1 Xi S ρ l := by
  rw [← slicePot_scale]
  exact slicePot_mono_kap hL hk2 h hXi S ρ l

#print axioms slicePot_scale
#print axioms slicePot_le_of_slack
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
