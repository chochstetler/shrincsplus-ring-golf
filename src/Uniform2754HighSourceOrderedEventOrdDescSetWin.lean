import Uniform2754HighSourceOrderedEventOrdMeetPar
import Uniform2754HighSourceOrderedEventOrdParentWindowIter
/-!
The `k`-fold kid set and the windows (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`mem_descSet`          : `z ∈ DescSet S k ↔ ∃ x ∈ S, Desc x k z` (the set form and the pointwise form of the `k`-fold kids agree).
`descSet_union`        : `DescSet (S ∪ T) k = DescSet S k ∪ DescSet T k`.
`meet_descSet_windows` : if some `k`-fold kid of `S` has `cc z = c0 + t`, `t < n`, then `S` has a site `x` with `cc x = 1025^k c0 + w + i`, `w ∈ Shifts k`, `i < wd n k`:
a slice meeting a window `k` dates ahead forces the current slice into one of the `2^k` windows of `desc_parent_windows`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem mem_descSet (S : Finset Site) (k : ℕ) : ∀ z : Site, z ∈ DescSet S k ↔ ∃ x ∈ S, Desc x k z := by
  induction k with
  | zero =>
    intro z
    simp only [DescSet, Desc]
    constructor
    · intro h; exact ⟨z, h, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  | succ k ih =>
    intro z
    simp only [DescSet]
    rw [mem_kids]
    constructor
    · rintro ⟨y, hy, b, rfl⟩
      obtain ⟨x, hx, hd⟩ := (ih y).1 hy
      exact ⟨x, hx, y, b, hd, rfl⟩
    · rintro ⟨x, hx, y, b, hd, hz⟩
      exact ⟨y, (ih y).2 ⟨x, hx, hd⟩, b, hz.symm⟩

theorem descSet_union (S T : Finset Site) (k : ℕ) : DescSet (S ∪ T) k = DescSet S k ∪ DescSet T k := by
  ext z
  simp only [Finset.mem_union, mem_descSet]
  constructor
  · rintro ⟨x, hx, hd⟩
    rcases hx with hx | hx
    · exact Or.inl ⟨x, hx, hd⟩
    · exact Or.inr ⟨x, hx, hd⟩
  · rintro (⟨x, hx, hd⟩ | ⟨x, hx, hd⟩)
    · exact ⟨x, Or.inl hx, hd⟩
    · exact ⟨x, Or.inr hx, hd⟩

theorem meet_descSet_windows (S : Finset Site) (k : ℕ) {c0 : ZMod 2049} {n : ℕ}
    (h : ∃ z ∈ DescSet S k, ∃ t : ℕ, t < n ∧ cc z = c0 + (t : ZMod 2049)) :
    ∃ x ∈ S, ∃ w ∈ Shifts k, ∃ i : ℕ, i < wd n k ∧ cc x = 1025 ^ k * c0 + w + (i : ZMod 2049) := by
  obtain ⟨z, hz, t, ht, hct⟩ := h
  obtain ⟨x, hx, hd⟩ := (mem_descSet S k z).1 hz
  obtain ⟨w, hw, i, hi, e⟩ := desc_parent_windows k ht hct hd
  exact ⟨x, hx, w, hw, i, hi, e⟩

#print axioms mem_descSet
#print axioms descSet_union
#print axioms meet_descSet_windows
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
