import Uniform2754HighSourceOrderedEventCoverDedupe
/-!
Small facts for restricting the leaf hypothesis to the cells of one cover family (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`map_subtype_subset` : for a `Finset S` of cells and `S'' : Finset ↥S`, `S''.map (Function.Embedding.subtype _) ⊆ S`.
  This is the exact inclusion needed in `dedupe_cells_union` (the step `hleaf i (S''.map ...)`) if `hleaf` is restricted to `S' ⊆ S`.
`cellSet_mono` : if `∀ d, L d ⊆ L' d` (as lists, by membership) then `cellSet L ⊆ cellSet L'`.
`mem_cellSet_of_mem` : `cell ∈ L d` gives `cell ∈ cellSet L`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open scoped Classical
noncomputable section

theorem map_subtype_subset (S : Finset Contacts.Cell) (S'' : Finset ↥S) :
    S''.map (Function.Embedding.subtype _) ⊆ S := by
  intro cell hc
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hc
  exact a.2

theorem mem_cellSet_of_mem {D : Type} [Fintype D] (L : D → List Contacts.Cell) {d : D} {cell : Contacts.Cell}
    (h : cell ∈ L d) : cell ∈ cellSet L :=
  (mem_cellSet L cell).2 ⟨d, h⟩

theorem cellSet_mono {D : Type} [Fintype D] {L L' : D → List Contacts.Cell}
    (h : ∀ d, ∀ cell ∈ L d, cell ∈ L' d) : cellSet L ⊆ cellSet L' := by
  intro cell hc
  obtain ⟨d, hd⟩ := (mem_cellSet L cell).1 hc
  exact mem_cellSet_of_mem L' (h d cell hd)

#print axioms map_subtype_subset
#print axioms mem_cellSet_of_mem
#print axioms cellSet_mono
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
