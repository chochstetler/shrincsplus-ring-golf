import Uniform2754HighSourceOrderedEventOrdSeparation
import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
Descendants in chain coordinates (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`desc_cc` : every depth-`k` descendant `z` of `x` has `cc z = 2^k cc x - 2 j` for some `j < 2^k`: the `2^k` descendants fill every other value of a block of `2^(k+1)` consecutive chain values
(the chain-coordinate form of `desc_interval`; for `k = 1` it is `pair_kids_cc`'s `2 v` and `2 v - 2`).
`desc_cc_sub` : two depth-`k` descendants of one site differ in `cc` by `2 d` with `|d| < 2^k`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem desc_cc {x : Site} : ∀ {k : ℕ} {z : Site}, Desc x k z →
    ∃ j : ℕ, j < 2 ^ k ∧ cc z = 2 ^ k * cc x - 2 * (j : ZMod 2049) := by
  intro k
  induction k with
  | zero =>
    intro z h
    refine ⟨0, by norm_num, ?_⟩
    simp only [Desc] at h
    subst h
    simp
  | succ k ih =>
    intro z h
    obtain ⟨y, b, hy, rfl⟩ := h
    obtain ⟨j, hj, e⟩ := ih hy
    refine ⟨2 * j + b.toNat, ?_, ?_⟩
    · have hb : b.toNat ≤ 1 := by cases b <;> simp
      rw [pow_succ]
      omega
    · rw [cc_step, e]
      push_cast
      ring

theorem desc_cc_sub {x z z' : Site} {k : ℕ} (h1 : Desc x k z) (h2 : Desc x k z') :
    ∃ d : ℤ, -(2 ^ k : ℤ) < d ∧ d < 2 ^ k ∧ cc z' - cc z = 2 * (d : ZMod 2049) := by
  obtain ⟨j, hj, e1⟩ := desc_cc h1
  obtain ⟨j', hj', e2⟩ := desc_cc h2
  refine ⟨(j : ℤ) - j', ?_, ?_, ?_⟩
  · have : (j' : ℤ) < 2 ^ k := by exact_mod_cast hj'
    omega
  · have : (j : ℤ) < 2 ^ k := by exact_mod_cast hj
    omega
  · rw [e1, e2]
    push_cast
    ring

#print axioms desc_cc
#print axioms desc_cc_sub
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
