import Uniform2754HighSourceOrderedEventCoverCellSub
/-!
`dedupe_cells_union` with the leaf hypothesis restricted to subsets of the cell set (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`dedupe_cells_union_restr` : the same statement as `dedupe_cells_union`, but `hleaf` is only required for `S' ⊆ S` (the cells of the cover family), not for every `Finset` of cells.  The proof is the old one with `map_subtype_subset` supplying the inclusion.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

theorem dedupe_cells_union_restr (k : Fin 3) {q : ℕ}
    (Cls' : (Fin q → Ticket → Prop) → Prop) (R : Bucket q → Prop) (V : ℚ) (hV : 0 ≤ V)
    (hnext : BoxIH Cls' R (fun _ => V)) (H : Fin q → Ticket → Prop)
    (S : Finset Contacts.Cell) (r : ℕ → ℚ)
    (hcls : ∀ f : S → Fin q,
      Cls' (fun i y => H i y ∧ ∀ κ : S, f κ = i → heldBy k y κ.1))
    (hleaf : ∀ (i : Fin q) (S' : Finset Contacts.Cell), S' ⊆ S →
      probability (fun y => H i y ∧ ∀ cell ∈ S', heldBy k y cell) ≤
        probability (H i) * ∏ cell ∈ S', r cell.date) :
    probability (fun b : Bucket q => history H b ∧
        ((∀ cell ∈ S, cell.holds (Event.tapes k b)) ∧ R b)) ≤
      probability (history H) * ((∏ cell ∈ S, ((q : ℚ) * r cell.date)) * V) := by
  have e : probability (fun b : Bucket q => history H b ∧
      ((∀ cell ∈ S, cell.holds (Event.tapes k b)) ∧ R b)) =
      probability (fun b : Bucket q => history H b ∧
        (∀ κ : S, ∃ i, heldBy k (b i) κ.1) ∧ R b) := by
    refine prob_congr fun b => ?_
    constructor
    · rintro ⟨hb, hc, hR⟩
      exact ⟨hb, fun κ => (holds_iff_heldBy k b _).mp (hc κ.1 κ.2), hR⟩
    · rintro ⟨hb, hc, hR⟩
      exact ⟨hb, fun cell hcell => (holds_iff_heldBy k b _).mpr (hc ⟨cell, hcell⟩), hR⟩
  rw [e]
  have := witness_union_rest (K := S) Cls' R V hV hnext H (fun κ y => heldBy k y κ.1)
    (fun κ => r κ.1.date) hcls (fun i S'' => by
      have h1 := hleaf i (S''.map (Function.Embedding.subtype _)) (map_subtype_subset S S'')
      refine le_trans (le_of_eq (prob_congr fun y => ?_)) (le_trans h1 (le_of_eq ?_))
      · simp
      · rw [Finset.prod_map]; rfl)
  rwa [Finset.prod_coe_sort S (fun cell => (q : ℚ) * r cell.date)] at this

#print axioms dedupe_cells_union_restr
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
