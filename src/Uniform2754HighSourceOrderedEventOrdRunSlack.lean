import Uniform2754HighSourceOrderedEventOrdRunPot
/-!
Per-site slack in the run potential (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names; imports only OrdRunPot.

`runPot_scale`       : `runPot Lam (c * kap) n = c ^ n * runPot Lam kap n`.
`runPot_le_of_slack` : `0 ≤ kap2`, `kap2 ≤ c * kap1`, `0 ≤ Lam` give `runPot Lam kap2 n ≤ c ^ n * runPot Lam kap1 n`:
a per-site factor `c` between two activities costs `c ^ n` over a run of `n` sites.
`one_le_slack_pow`, `slack_pow_mono` : for `1 ≤ c`, `1 ≤ c ^ n` and `c ^ m ≤ c ^ n` for `m ≤ n` (the slack grows with the block length).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
noncomputable section

theorem runPot_scale (Lam c kap : ℝ) (n : ℕ) : runPot Lam (c * kap) n = c ^ n * runPot Lam kap n := by
  unfold runPot
  rw [mul_pow]
  ring

theorem runPot_le_of_slack {Lam kap1 kap2 c : ℝ} (hL : 0 ≤ Lam) (hk2 : 0 ≤ kap2) (h : kap2 ≤ c * kap1) (n : ℕ) :
    runPot Lam kap2 n ≤ c ^ n * runPot Lam kap1 n := by
  rw [← runPot_scale]
  exact runPot_mono_kap hL hk2 h n

theorem one_le_slack_pow {c : ℝ} (hc : 1 ≤ c) (n : ℕ) : 1 ≤ c ^ n := one_le_pow₀ hc

theorem slack_pow_mono {c : ℝ} (hc : 1 ≤ c) {m n : ℕ} (h : m ≤ n) : c ^ m ≤ c ^ n := pow_le_pow_right₀ hc h

#print axioms runPot_scale
#print axioms runPot_le_of_slack
#print axioms one_le_slack_pow
#print axioms slack_pow_mono
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
