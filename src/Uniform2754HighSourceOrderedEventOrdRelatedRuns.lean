import Uniform2754HighSourceOrderedEventOrdRelatedPairs
/-!
Related runs lie in a window (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

A run of `l` sites at `x` is `avIvl x l` (with its antipode copy `avIvl (sh x) l`).  `related_runs_window` : if a site `u` of the run at `x` (index `i < l`, in the plain or shifted copy) and a site `u'` of the run at `x'`
(index `j < l'`, plain or shifted) are `AntiOff` in either direction, then `zc x' = zc x + c + (i - j)` for one of the six offsets `c ∈ {+-511, +-512, +-513}` of `related_pairs_six`.
So the partner run starts in a window of `l + l' - 1` consecutive residues around each of the six centres: the number of related runs of length `l'` is at most `6 (l + l' - 1)` for runs of disjoint
supports, and for runs of length 1 it is the six pair offsets.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem related_runs_window {x x' u u' : Site} {i j : ℕ}
    (hu : zc u = zc x + (i : ZMod 2049) ∨ zc u = zc (sh x) + (i : ZMod 2049))
    (hu' : zc u' = zc x' + (j : ZMod 2049) ∨ zc u' = zc (sh x') + (j : ZMod 2049))
    (h : AntiOff u u' ∨ AntiOff u' u) :
    ∃ c : ZMod 2049, (c = 511 ∨ c = 512 ∨ c = 513 ∨ c = -511 ∨ c = -512 ∨ c = -513) ∧
      zc x' = zc x + c + ((i : ZMod 2049) - (j : ZMod 2049)) := by
  obtain ⟨e, he, hue⟩ : ∃ e : ZMod 2049, (e = 0 ∨ e = 1024) ∧ zc u = zc x + (i : ZMod 2049) + e := by
    rcases hu with hu | hu
    · exact ⟨0, Or.inl rfl, by rw [hu]; ring⟩
    · exact ⟨1024, Or.inr rfl, by rw [hu, sh_zc]; ring⟩
  obtain ⟨e', he', hue'⟩ : ∃ e' : ZMod 2049, (e' = 0 ∨ e' = 1024) ∧ zc u' = zc x' + (j : ZMod 2049) + e' := by
    rcases hu' with hu' | hu'
    · exact ⟨0, Or.inl rfl, by rw [hu']; ring⟩
    · exact ⟨1024, Or.inr rfl, by rw [hu', sh_zc]; ring⟩
  have key : ∀ δ : ZMod 2049, (δ = 512 ∨ δ = 1537 ∨ δ = 1536) →
      (zc u' = zc u + δ ∨ zc u = zc u' + δ) →
      ∃ c : ZMod 2049, (c = 511 ∨ c = 512 ∨ c = 513 ∨ c = -511 ∨ c = -512 ∨ c = -513) ∧
        zc x' = zc x + c + ((i : ZMod 2049) - (j : ZMod 2049)) := by
    intro δ hδ hz
    have hh : (zc x' + (j : ZMod 2049)) + e' = (zc x + (i : ZMod 2049)) + e + δ ∨
        (zc x + (i : ZMod 2049)) + e = (zc x' + (j : ZMod 2049)) + e' + δ := by
      rcases hz with hz | hz
      · left; rw [← hue, ← hue']; exact hz
      · right; rw [← hue, ← hue']; exact hz
    rcases six_core (zc x + (i : ZMod 2049)) (zc x' + (j : ZMod 2049)) e e' δ he he' hδ hh with
      hc | hc | hc | hc | hc | hc
    · exact ⟨511, Or.inl rfl, by linear_combination hc⟩
    · exact ⟨512, Or.inr (Or.inl rfl), by linear_combination hc⟩
    · exact ⟨513, Or.inr (Or.inr (Or.inl rfl)), by linear_combination hc⟩
    · exact ⟨-511, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by linear_combination hc⟩
    · exact ⟨-512, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by linear_combination hc⟩
    · exact ⟨-513, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by linear_combination hc⟩
  rcases h with h | h
  · rcases antiOff_zc h with hz | hz | hz
    · exact key 512 (Or.inl rfl) (Or.inl hz)
    · exact key 1537 (Or.inr (Or.inl rfl)) (Or.inl hz)
    · exact key 1536 (Or.inr (Or.inr rfl)) (Or.inl hz)
  · rcases antiOff_zc h with hz | hz | hz
    · exact key 512 (Or.inl rfl) (Or.inr hz)
    · exact key 1537 (Or.inr (Or.inl rfl)) (Or.inr hz)
    · exact key 1536 (Or.inr (Or.inr rfl)) (Or.inr hz)

#print axioms related_runs_window
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
