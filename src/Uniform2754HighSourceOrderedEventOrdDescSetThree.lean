import Uniform2754HighSourceOrderedEventOrdDescSetWin
import Uniform2754HighSourceOrderedEventOrdParentWindowThree
/-!
Windows of at most three sites (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`meet_descSet_windows_three` : for `k >= 1` and a window of at most `4` values, a `k`-fold kid of `S` in the window gives a site `x` of `S` with `cc x = 1025^k c0 + w + i`, `w ∈ Shifts k`, `i < 3`:
the `2^k` windows of the level-`k` regions have at most three sites.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem meet_descSet_windows_three (S : Finset Site) {k n : ℕ} {c0 : ZMod 2049} (hn : n ≤ 4) (hk : 1 ≤ k)
    (h : ∃ z ∈ DescSet S k, ∃ t : ℕ, t < n ∧ cc z = c0 + (t : ZMod 2049)) :
    ∃ x ∈ S, ∃ w ∈ Shifts k, ∃ i : ℕ, i < 3 ∧ cc x = 1025 ^ k * c0 + w + (i : ZMod 2049) := by
  obtain ⟨x, hx, w, hw, i, hi, e⟩ := meet_descSet_windows S k h
  exact ⟨x, hx, w, hw, i, lt_of_lt_of_le hi (wd_four_le_three k n hn hk), e⟩

#print axioms meet_descSet_windows_three
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
