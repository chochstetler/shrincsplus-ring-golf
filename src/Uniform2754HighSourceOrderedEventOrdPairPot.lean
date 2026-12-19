import Uniform2754HighSourceOrderedEventOrdRunPot
/-!
Potential of one and two runs (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names; independent of the Site chain.

`listPot_nil`, `listPot_single`, `listPot_two` : `listPot [] = 1`, `listPot [n] = runPot n`, `listPot [a, b] = runPot a * runPot b`.
`runPot_add` : `runPot Lam kap (a + b) * Lam = runPot Lam kap a * runPot Lam kap b`: merging two runs of lengths `a`, `b` into one of length `a + b` saves exactly one factor `Lam`.
`listPot_two_eq` : `listPot [a, b] = Lam * Lam * kap ^ (a + b)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
noncomputable section

theorem listPot_nil (Lam kap : ℝ) : listPot Lam kap [] = 1 := by
  simp [listPot]

theorem listPot_single (Lam kap : ℝ) (n : ℕ) : listPot Lam kap [n] = runPot Lam kap n := by
  simp [listPot]

theorem listPot_two (Lam kap : ℝ) (a b : ℕ) :
    listPot Lam kap [a, b] = runPot Lam kap a * runPot Lam kap b := by
  simp [listPot]

theorem runPot_add (Lam kap : ℝ) (a b : ℕ) :
    runPot Lam kap (a + b) * Lam = runPot Lam kap a * runPot Lam kap b := by
  unfold runPot
  rw [pow_add]
  ring

theorem listPot_two_eq (Lam kap : ℝ) (a b : ℕ) :
    listPot Lam kap [a, b] = Lam * Lam * kap ^ (a + b) := by
  rw [listPot_two]
  unfold runPot
  rw [pow_add]
  ring

#print axioms listPot_nil
#print axioms listPot_single
#print axioms listPot_two
#print axioms runPot_add
#print axioms listPot_two_eq
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
