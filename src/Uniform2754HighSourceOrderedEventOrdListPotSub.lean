import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Uniform2754HighSourceOrderedEventOrdRunPot
/-!
Dropping runs lowers the potential (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names; independent of the Site chain.

`one_le_runPot`        : `1 ≤ Lam` and `1 ≤ kap` give `1 ≤ runPot Lam kap n`.
`listPot_cons_le`      : `listPot l ≤ listPot (n :: l)` (adding a run raises the potential) when `1 ≤ Lam`, `1 ≤ kap`.
`listPot_le_of_sublist`: `l1 <+ l2` gives `listPot l1 ≤ listPot l2`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
noncomputable section

theorem one_le_runPot {Lam kap : ℝ} (hL : 1 ≤ Lam) (hk : 1 ≤ kap) (n : ℕ) : 1 ≤ runPot Lam kap n := by
  unfold runPot
  have := one_le_pow₀ (n := n) hk
  nlinarith

theorem listPot_cons_le {Lam kap : ℝ} (hL : 1 ≤ Lam) (hk : 1 ≤ kap) (n : ℕ) (l : List ℕ) :
    listPot Lam kap l ≤ listPot Lam kap (n :: l) := by
  have h := listPot_nonneg (zero_le_one.trans hL) (zero_le_one.trans hk) l
  have h1 := one_le_runPot hL hk n
  show listPot Lam kap l ≤ runPot Lam kap n * listPot Lam kap l
  nlinarith

theorem listPot_le_of_sublist {Lam kap : ℝ} (hL : 1 ≤ Lam) (hk : 1 ≤ kap) {l1 l2 : List ℕ}
    (h : List.Sublist l1 l2) : listPot Lam kap l1 ≤ listPot Lam kap l2 := by
  induction h with
  | slnil => exact le_refl _
  | cons n _ ih => exact ih.trans (listPot_cons_le hL hk n _)
  | cons_cons n _ ih =>
    exact mul_le_mul_of_nonneg_left ih (zero_le_one.trans (one_le_runPot hL hk n))

#print axioms one_le_runPot
#print axioms listPot_cons_le
#print axioms listPot_le_of_sublist
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
