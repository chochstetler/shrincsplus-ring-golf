import Uniform2754HighSourceOrderedEventOrdRunSlack
/-!
Per-site slack for a list of runs (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names; imports only OrdRunSlack.

`listPot_scale`       : `listPot Lam (c * kap) l = c ^ l.sum * listPot Lam kap l` (the exponent is the total number of occupied sites).
`listPot_le_of_slack` : `0 ≤ Lam`, `0 ≤ kap2`, `kap2 ≤ c * kap1`, `0 ≤ kap1` give `listPot Lam kap2 l ≤ c ^ l.sum * listPot Lam kap1 l`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
noncomputable section

theorem listPot_scale (Lam c kap : ℝ) : ∀ l : List ℕ, listPot Lam (c * kap) l = c ^ l.sum * listPot Lam kap l := by
  intro l
  induction l with
  | nil => simp [listPot]
  | cons n l ih =>
    simp only [listPot, List.sum_cons, runPot_scale, ih, pow_add]
    ring

theorem listPot_le_of_slack {Lam kap1 kap2 c : ℝ} (hL : 0 ≤ Lam) (hk1 : 0 ≤ kap1) (hk2 : 0 ≤ kap2)
    (h : kap2 ≤ c * kap1) (l : List ℕ) :
    listPot Lam kap2 l ≤ c ^ l.sum * listPot Lam kap1 l := by
  rw [← listPot_scale]
  exact listPot_mono_kap hL hk2 h l

#print axioms listPot_scale
#print axioms listPot_le_of_slack
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
