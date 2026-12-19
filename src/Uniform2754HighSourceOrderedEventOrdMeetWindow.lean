import Uniform2754HighSourceOrderedEventOrdParNWindow
/-!
`Meet S (window c0 n)` in pointwise form (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`meet_window_iff` : `Meet S (window c0 n) ↔ ∃ x ∈ S, ∃ i < n, cc x = c0 + i`.
`meet_window_four` : the same for the root-facing window `A_s` of four values.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem meet_window_iff (S : Finset Site) (c0 : ZMod 2049) (n : ℕ) :
    Meet S (window c0 n) ↔ ∃ x ∈ S, ∃ i : ℕ, i < n ∧ c0 + (i : ZMod 2049) = cc x := by
  unfold Meet
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨i, hi, e⟩ := mem_window.1 h
    exact ⟨x, hx, i, hi, e⟩
  · rintro ⟨x, hx, i, hi, e⟩
    exact ⟨x, hx, mem_window.2 ⟨i, hi, e⟩⟩

theorem meet_window_four (S : Finset Site) (c0 : ZMod 2049) :
    Meet S (window c0 4) ↔ ∃ x ∈ S, cc x = c0 ∨ cc x = c0 + 1 ∨ cc x = c0 + 2 ∨ cc x = c0 + 3 := by
  rw [meet_window_iff]
  constructor
  · rintro ⟨x, hx, i, hi, e⟩
    refine ⟨x, hx, ?_⟩
    interval_cases i
    · left; simpa using e.symm
    · right; left; simpa using e.symm
    · right; right; left; simpa using e.symm
    · right; right; right; simpa using e.symm
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    rcases h with h | h | h | h
    · exact ⟨0, by norm_num, by simpa using h.symm⟩
    · exact ⟨1, by norm_num, by simpa using h.symm⟩
    · exact ⟨2, by norm_num, by simpa using h.symm⟩
    · exact ⟨3, by norm_num, by simpa using h.symm⟩

#print axioms meet_window_iff
#print axioms meet_window_four
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
