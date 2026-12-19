import Uniform2754HighSourceOrderedEventCoverDedupeRestr
/-!
`cover_step_dedupe` with both hypotheses restricted to the cells of ONE cover family (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`cover_step_dedupe_restr` : the statement of `cover_step_dedupe`, but `hcls` only for `f : cellSet(covers c) -> Fin q` and `hleaf` only for `S` subset of `cellSet(covers c)`, for each cover family `c`; the proof is the old one with `dedupe_cells_union_restr` and `hcls H hH c`, `hleaf H hH c`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local instance] cellDecEq

theorem cover_step_dedupe_restr (k : Fin 3) {q : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (Cls Cls' : (Fin q → Ticket → Prop) → Prop) (tt : D → ℕ) (ss : D → Site) (T : ℕ)
    (hj : ∀ d, tt d ≤ T) (hT : T ≤ 46) (r : ℕ → ℚ) (Rx : Bucket q → Prop)
    (Vn : ((d : D) → BCover (T - tt d)) → ℚ) (hVn : ∀ c, 0 ≤ Vn c)
    (hnext : ∀ c : (d : D) → BCover (T - tt d),
      BoxIH Cls' (fun b : Bucket q => (∀ d, ∀ s ∈ BCover.front (T - tt d) (c d) (tt d) (ss d),
          Joined (Event.tapes k b) (46 - T) T s) ∧ Rx b) (fun _ => Vn c))
    (hcls : ∀ H, Cls H → ∀ c : (d : D) → BCover (T - tt d),
      ∀ f : (cellSet (fun d => BCover.cells (T - tt d) (c d) (tt d) (ss d))) → Fin q,
      Cls' (fun i y => H i y ∧ ∀ κ : (cellSet (fun d => BCover.cells (T - tt d) (c d) (tt d) (ss d))),
        f κ = i → heldBy k y κ.1))
    (hleaf : ∀ H, Cls H → ∀ c : (d : D) → BCover (T - tt d), ∀ (i : Fin q) (S : Finset Contacts.Cell),
      S ⊆ cellSet (fun d => BCover.cells (T - tt d) (c d) (tt d) (ss d)) →
      probability (fun y => H i y ∧ ∀ cell ∈ S, heldBy k y cell) ≤
        probability (H i) * ∏ cell ∈ S, r cell.date) :
    BoxIH Cls (fun b : Bucket q => (∀ d,
        Joined (Event.tapes k b) (46 - tt d) (tt d) (ss d)) ∧ Rx b)
      (fun _ => ∑ c : (d : D) → BCover (T - tt d),
        (∏ cell ∈ cellSet (fun d => BCover.cells (T - tt d) (c d) (tt d) (ss d)),
          ((q : ℚ) * r cell.date)) * Vn c) := by
  intro H hH
  set Rc : ((d : D) → BCover (T - tt d)) → Bucket q → Prop := fun c b =>
    (∀ d, ∀ s ∈ BCover.front (T - tt d) (c d) (tt d) (ss d),
      Joined (Event.tapes k b) (46 - T) T s) ∧ Rx b with hRc
  have stepA := prob_le_sum
    (fun b : Bucket q => history H b ∧ ((∀ d,
      Joined (Event.tapes k b) (46 - tt d) (tt d) (ss d)) ∧ Rx b))
    (fun (c : (d : D) → BCover (T - tt d)) (b : Bucket q) => history H b ∧
      ((∀ d, ∀ cell ∈ BCover.cells (T - tt d) (c d) (tt d) (ss d),
        cell.holds (Event.tapes k b)) ∧ Rc c b))
    (by
      rintro b ⟨hb, hJ, hRx⟩
      have key : ∀ d, ∃ c' : BCover (T - tt d),
          (∀ cell ∈ BCover.cells (T - tt d) c' (tt d) (ss d), cell.holds (Event.tapes k b)) ∧
          ∀ s ∈ BCover.front (T - tt d) c' (tt d) (ss d), Joined (Event.tapes k b) (46 - T) T s := by
        intro d
        obtain ⟨c, hc1, hc2⟩ := split_cover (Event.tapes k b) (hJ d) (k := T - tt d)
          (by have := hj d; omega)
        refine ⟨c, fun cell hcell => (hc1 cell hcell).1, fun s hs => ?_⟩
        have e1 : 46 - tt d - (T - tt d) = 46 - T := by have := hj d; omega
        have e2 : tt d + (T - tt d) = T := by have := hj d; omega
        have := hc2 s hs
        rwa [e1, e2] at this
      choose c hc using key
      exact ⟨c, hb, fun d => (hc d).1, fun d => (hc d).2, hRx⟩)
  have stepB : ∀ c : (d : D) → BCover (T - tt d),
      probability (fun b : Bucket q => history H b ∧
        ((∀ d, ∀ cell ∈ BCover.cells (T - tt d) (c d) (tt d) (ss d),
          cell.holds (Event.tapes k b)) ∧ Rc c b)) ≤
        probability (history H) *
          ((∏ cell ∈ cellSet (fun d => BCover.cells (T - tt d) (c d) (tt d) (ss d)),
            ((q : ℚ) * r cell.date)) * Vn c) := by
    intro c
    have e : probability (fun b : Bucket q => history H b ∧
        ((∀ d, ∀ cell ∈ BCover.cells (T - tt d) (c d) (tt d) (ss d),
          cell.holds (Event.tapes k b)) ∧ Rc c b)) =
        probability (fun b : Bucket q => history H b ∧
          ((∀ cell ∈ cellSet (fun d => BCover.cells (T - tt d) (c d) (tt d) (ss d)),
            cell.holds (Event.tapes k b)) ∧ Rc c b)) := by
      refine prob_congr fun b => ?_
      constructor
      · rintro ⟨hb, hc, hR⟩
        exact ⟨hb, fun cell hcell => by
          obtain ⟨d, hd⟩ := (mem_cellSet _ cell).mp hcell
          exact hc d cell hd, hR⟩
      · rintro ⟨hb, hc, hR⟩
        exact ⟨hb, fun d cell hcell => hc cell ((mem_cellSet _ cell).mpr ⟨d, hcell⟩), hR⟩
    rw [e]
    exact dedupe_cells_union_restr k Cls' (Rc c) (Vn c) (hVn c) (hnext c) H _ r
      (hcls H hH c) (hleaf H hH c)
  calc probability (fun b : Bucket q => history H b ∧ ((∀ d,
        Joined (Event.tapes k b) (46 - tt d) (tt d) (ss d)) ∧ Rx b))
      ≤ ∑ c : (d : D) → BCover (T - tt d), probability (fun b : Bucket q => history H b ∧
        ((∀ d, ∀ cell ∈ BCover.cells (T - tt d) (c d) (tt d) (ss d),
          cell.holds (Event.tapes k b)) ∧ Rc c b)) := stepA
    _ ≤ ∑ c : (d : D) → BCover (T - tt d), probability (history H) *
        ((∏ cell ∈ cellSet (fun d => BCover.cells (T - tt d) (c d) (tt d) (ss d)),
          ((q : ℚ) * r cell.date)) * Vn c) := Finset.sum_le_sum fun c _ => stepB c
    _ = probability (history H) * ∑ c : (d : D) → BCover (T - tt d),
        (∏ cell ∈ cellSet (fun d => BCover.cells (T - tt d) (c d) (tt d) (ss d)),
          ((q : ℚ) * r cell.date)) * Vn c := by
        rw [Finset.mul_sum]

#print axioms cover_step_dedupe_restr
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
