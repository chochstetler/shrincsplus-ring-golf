import Uniform2754HighSourceOrderedEventOrdMeetPar
/-!
Algebra of `Meet` (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`meet_union_region` : `Meet S (A ∪ B) ↔ Meet S A ∨ Meet S B`.
`meet_union_set`    : `Meet (S ∪ T) ρ ↔ Meet S ρ ∨ Meet T ρ`.
`meet_mono_region`  : `A ⊆ B` and `Meet S A` give `Meet S B`.
`meet_mono_set`     : `S ⊆ T` and `Meet S ρ` give `Meet T ρ`.
`not_meet_empty`    : `¬ Meet S ∅` and `not_meet_of_empty_set` : `¬ Meet ∅ ρ`.
These are the rules the root-facing indicators `[S meets ρ]` of the potential obey when `S` and the regions are combined.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem meet_union_region (S : Finset Site) (A B : Finset (ZMod 2049)) :
    Meet S (A ∪ B) ↔ Meet S A ∨ Meet S B := by
  unfold Meet
  constructor
  · rintro ⟨x, hx, h⟩
    rcases Finset.mem_union.1 h with h | h
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨x, hx, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, hx, Finset.mem_union_left _ h⟩
    · exact ⟨x, hx, Finset.mem_union_right _ h⟩

theorem meet_union_set (S T : Finset Site) (ρ : Finset (ZMod 2049)) :
    Meet (S ∪ T) ρ ↔ Meet S ρ ∨ Meet T ρ := by
  unfold Meet
  constructor
  · rintro ⟨x, hx, h⟩
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨x, hx, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, Finset.mem_union_left _ hx, h⟩
    · exact ⟨x, Finset.mem_union_right _ hx, h⟩

theorem meet_mono_region {S : Finset Site} {A B : Finset (ZMod 2049)} (h : A ⊆ B) (hm : Meet S A) :
    Meet S B := by
  obtain ⟨x, hx, hxA⟩ := hm
  exact ⟨x, hx, h hxA⟩

theorem meet_mono_set {S T : Finset Site} {ρ : Finset (ZMod 2049)} (h : S ⊆ T) (hm : Meet S ρ) :
    Meet T ρ := by
  obtain ⟨x, hx, hxρ⟩ := hm
  exact ⟨x, h hx, hxρ⟩

theorem not_meet_empty (S : Finset Site) : ¬ Meet S ∅ := by
  rintro ⟨x, _, h⟩
  exact absurd h (Finset.notMem_empty _)

theorem not_meet_of_empty_set (ρ : Finset (ZMod 2049)) : ¬ Meet (∅ : Finset Site) ρ := by
  rintro ⟨x, h, _⟩
  exact absurd h (Finset.notMem_empty _)

#print axioms meet_union_region
#print axioms meet_union_set
#print axioms meet_mono_region
#print axioms meet_mono_set
#print axioms not_meet_empty
#print axioms not_meet_of_empty_set
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
