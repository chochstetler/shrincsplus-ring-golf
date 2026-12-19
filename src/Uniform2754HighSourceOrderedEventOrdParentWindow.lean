import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
The level-1 region in chain coordinates (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`cc_parent`      : `z = step y b` gives `cc y = 1025 * cc z + b` (`1025 = 1/2` modulo `2049`): the parents of a site `c` are `c/2` and `c/2 + 1`.
`parent_window`  : if `cc z = c0 + t` with `t < 4` (four consecutive chain values, the window `A`), the parent `y` of `z` has `cc y = 1025 c0 + i` or `1025 c0 + 1025 + i` for some `i < 3`:
the parents of four consecutive sites lie in TWO windows of three consecutive sites, half a cycle (`1025`) apart (the level-1 regions of the root-facing factor).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem cc_parent {y z : Site} {b : Bool} (h : z = step y b) :
    cc y = 1025 * cc z + ((b.toNat : ℕ) : ZMod 2049) := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  have hz := cc_step y b
  rw [← h] at hz
  linear_combination (-1025) * hz + (((b.toNat : ℕ) : ZMod 2049) - cc y) * h0

theorem parent_window {y z : Site} {b : Bool} {c0 : ZMod 2049} {t : ℕ} (ht : t < 4)
    (hz : cc z = c0 + (t : ZMod 2049)) (h : z = step y b) :
    ∃ i : ℕ, i < 3 ∧ (cc y = 1025 * c0 + (i : ZMod 2049) ∨ cc y = 1025 * c0 + 1025 + (i : ZMod 2049)) := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  have hb : b.toNat ≤ 1 := by cases b <;> simp
  have e := cc_parent h
  rw [hz] at e
  interval_cases t
  · exact ⟨b.toNat, by omega, Or.inl (by push_cast at e ⊢; linear_combination e)⟩
  · exact ⟨b.toNat, by omega, Or.inr (by push_cast at e ⊢; linear_combination e)⟩
  · exact ⟨b.toNat + 1, by omega, Or.inl (by push_cast at e ⊢; linear_combination e + h0)⟩
  · exact ⟨b.toNat + 1, by omega, Or.inr (by push_cast at e ⊢; linear_combination e + h0)⟩

#print axioms cc_parent
#print axioms parent_window
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
