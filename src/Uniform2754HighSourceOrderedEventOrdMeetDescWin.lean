import Uniform2754HighSourceOrderedEventOrdDescSetWin
import Uniform2754HighSourceOrderedEventOrdMeetWindow
/-!
Region form of the window closure (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`shiftWindows k c0 n` : the union over `w ∈ Shifts k` of the windows `window (1025^k c0 + w) (wd n k)`.
`meet_descSet_shiftWindows` : if the `k`-fold kids of `S` meet `window c0 n`, then `S` meets `shiftWindows k c0 n`.
`meet_shiftWindows_iff`     : `Meet S (shiftWindows k c0 n)` iff some site `x ∈ S` has `cc x = 1025^k c0 + w + i` with `w ∈ Shifts k`, `i < wd n k`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def shiftWindows (k : ℕ) (c0 : ZMod 2049) (n : ℕ) : Finset (ZMod 2049) :=
  (Shifts k).biUnion (fun w => window (1025 ^ k * c0 + w) (wd n k))

theorem meet_shiftWindows_iff (S : Finset Site) (k : ℕ) (c0 : ZMod 2049) (n : ℕ) :
    Meet S (shiftWindows k c0 n) ↔
      ∃ x ∈ S, ∃ w ∈ Shifts k, ∃ i : ℕ, i < wd n k ∧ cc x = 1025 ^ k * c0 + w + (i : ZMod 2049) := by
  unfold Meet shiftWindows
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.1 h
    obtain ⟨i, hi, e⟩ := mem_window.1 hxw
    exact ⟨x, hx, w, hw, i, hi, by rw [← e]⟩
  · rintro ⟨x, hx, w, hw, i, hi, e⟩
    exact ⟨x, hx, Finset.mem_biUnion.2 ⟨w, hw, mem_window.2 ⟨i, hi, by rw [e]⟩⟩⟩

theorem meet_descSet_shiftWindows (S : Finset Site) (k : ℕ) {c0 : ZMod 2049} {n : ℕ}
    (h : Meet (DescSet S k) (window c0 n)) : Meet S (shiftWindows k c0 n) := by
  rw [meet_shiftWindows_iff]
  apply meet_descSet_windows S k
  obtain ⟨z, hz, hzw⟩ := h
  obtain ⟨t, ht, e⟩ := mem_window.1 hzw
  exact ⟨z, hz, t, ht, e.symm⟩

#print axioms meet_shiftWindows_iff
#print axioms meet_descSet_shiftWindows
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
