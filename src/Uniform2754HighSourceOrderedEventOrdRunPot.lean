import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
/-!
Potential of one run and of a list of runs (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names, independent of the Site chain.

`runPot Lam kap n = Lam * kap ^ n` for a run of length `n`.
`runPot_mono_kap`, `runPot_mono_len` : monotone in `kap ≥ 0` and (for `1 ≤ kap`) in the length.
`listPot Lam kap : List ℕ → ℝ` : product over the run lengths; `listPot_append`, `listPot_nonneg`, `listPot_mono_kap`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
noncomputable section

def runPot (Lam kap : ℝ) (n : ℕ) : ℝ := Lam * kap ^ n

theorem runPot_nonneg {Lam kap : ℝ} (hL : 0 ≤ Lam) (hk : 0 ≤ kap) (n : ℕ) : 0 ≤ runPot Lam kap n := by
  unfold runPot
  exact mul_nonneg hL (pow_nonneg hk n)

theorem runPot_mono_kap {Lam k1 k2 : ℝ} (hL : 0 ≤ Lam) (hk1 : 0 ≤ k1) (h : k1 ≤ k2) (n : ℕ) :
    runPot Lam k1 n ≤ runPot Lam k2 n := by
  unfold runPot
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk1 h n) hL

theorem runPot_mono_len {Lam kap : ℝ} (hL : 0 ≤ Lam) (hk : 1 ≤ kap) {m n : ℕ} (h : m ≤ n) :
    runPot Lam kap m ≤ runPot Lam kap n := by
  unfold runPot
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk h) hL

def listPot (Lam kap : ℝ) : List ℕ → ℝ
  | [] => 1
  | n :: l => runPot Lam kap n * listPot Lam kap l

theorem listPot_append (Lam kap : ℝ) (l1 l2 : List ℕ) :
    listPot Lam kap (l1 ++ l2) = listPot Lam kap l1 * listPot Lam kap l2 := by
  induction l1 with
  | nil => simp [listPot]
  | cons n l ih => simp [listPot, ih, mul_assoc]

theorem listPot_nonneg {Lam kap : ℝ} (hL : 0 ≤ Lam) (hk : 0 ≤ kap) : ∀ l : List ℕ, 0 ≤ listPot Lam kap l := by
  intro l
  induction l with
  | nil => simp [listPot]
  | cons n l ih => exact mul_nonneg (runPot_nonneg hL hk n) ih

theorem listPot_mono_kap {Lam k1 k2 : ℝ} (hL : 0 ≤ Lam) (hk1 : 0 ≤ k1) (h : k1 ≤ k2) :
    ∀ l : List ℕ, listPot Lam k1 l ≤ listPot Lam k2 l := by
  intro l
  induction l with
  | nil => simp [listPot]
  | cons n l ih =>
    exact mul_le_mul (runPot_mono_kap hL hk1 h n) ih (listPot_nonneg hL hk1 l)
      (runPot_nonneg hL (hk1.trans h) n)

#print axioms runPot_mono_kap
#print axioms listPot_append
#print axioms listPot_mono_kap
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
