import Uniform2754HighSourceOrderedEventOrdParentWindow
/-!
Parents of a window of any length (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`parent_window_gen` : if `cc z = c0 + t` with `t < n` (a window of `n` consecutive chain values) and `z = step y b`, then `cc y = 1025 c0 + i` or `1025 c0 + 1025 + i` for some `i <= (n - 1) / 2 + 1`:
the parents of `n` consecutive sites lie in two windows of at most `(n - 1) / 2 + 2` consecutive sites, half a cycle (`1025`) apart.  `n = 4` gives the level-1 windows (3 sites), `n = 3` and `n = 2` the level-2 windows.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem parent_window_gen {y z : Site} {b : Bool} {c0 : ZMod 2049} {t n : ℕ} (ht : t < n)
    (hz : cc z = c0 + (t : ZMod 2049)) (h : z = step y b) :
    ∃ i : ℕ, i ≤ (n - 1) / 2 + 1 ∧
      (cc y = 1025 * c0 + (i : ZMod 2049) ∨ cc y = 1025 * c0 + 1025 + (i : ZMod 2049)) := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  have hb : b.toNat ≤ 1 := by cases b <;> simp
  have e := cc_parent h
  rw [hz] at e
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' t
  · subst hm
    refine ⟨m + b.toNat, by omega, Or.inl ?_⟩
    push_cast at e ⊢
    linear_combination e + (m : ZMod 2049) * h0
  · subst hm
    refine ⟨m + b.toNat, by omega, Or.inr ?_⟩
    push_cast at e ⊢
    linear_combination e + (m : ZMod 2049) * h0

#print axioms parent_window_gen
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
