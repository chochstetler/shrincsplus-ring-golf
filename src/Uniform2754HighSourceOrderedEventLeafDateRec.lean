import Uniform2754HighSourceOrderedEventSetRecR
import Uniform2754HighSourceOrderedEventLeafDate
/-!
The set recursion with the one-cell leaf (rabatelr-1, CH47).  NOT BUILT here (the SetRecR closure is 6,118
modules); replay on Bram's Mac.  No `sorry`.  Additive.

* `vis_unique`, `sent_unique` : one helper holds at most one `vis` cell and at most one `sent` cell per date
  (`heldBy` is a function of the ticket and the date).
* `leaf_image` : the leaf for a subset of `Z.image mk`, `mk = Cell.vis u` or `Cell.sent u`, from the one-cell
  bound, by `leaf_of_unique`.
* `dedupe_cells_union_sub` : `dedupe_cells_union` with the leaf asked only on subsets of its cell set (that is
  all its proof uses).
* `setrecR_one` : `setrecR` with `hleaf` replaced by the one-cell bound `hone` (cells of date `t` under
  `Cls t`).  Same proof; the two leaf calls go through `leaf_image`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local instance] cellDecEq

theorem vis_unique (k : Fin 3) (y : Ticket) (t : ℕ) (s s' : Site)
    (h : heldBy k y (Contacts.Cell.vis t s)) (h' : heldBy k y (Contacts.Cell.vis t s')) :
    Contacts.Cell.vis t s = Contacts.Cell.vis t s' := by
  have e1 : (Event.path k y).site t = s := h
  have e2 : (Event.path k y).site t = s' := h'
  rw [← e1, ← e2]

theorem sent_unique (k : Fin 3) (y : Ticket) (t : ℕ) (s s' : Site)
    (h : heldBy k y (Contacts.Cell.sent t s)) (h' : heldBy k y (Contacts.Cell.sent t s')) :
    Contacts.Cell.sent t s = Contacts.Cell.sent t s' := by
  have e1 : step ((Event.path k y).site t) (!(Event.turn y t)) = s := h
  have e2 : step ((Event.path k y).site t) (!(Event.turn y t)) = s' := h'
  rw [← e1, ← e2]

theorem leaf_image (k : Fin 3) {q : ℕ} (H : Fin q → Ticket → Prop) (i : Fin q) (r : ℕ → ℚ)
    (u : ℕ) (hr : 0 ≤ r u) (mk : Site → Contacts.Cell) (hmk : ∀ s, (mk s).date = u)
    (huniq : ∀ y s s', heldBy k y (mk s) → heldBy k y (mk s') → mk s = mk s')
    (hone : ∀ cell : Contacts.Cell, cell.date = u →
      probability (fun y => H i y ∧ heldBy k y cell) ≤ probability (H i) * r u)
    (Z : Finset Site) (S' : Finset Contacts.Cell) (hS' : S' ⊆ Z.image mk) :
    probability (fun y => H i y ∧ ∀ cell ∈ S', heldBy k y cell) ≤
      probability (H i) * ∏ cell ∈ S', r cell.date := by
  have hmem : ∀ c ∈ S', ∃ s, c = mk s := fun c hc => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (hS' hc)
    exact ⟨s, rfl⟩
  refine leaf_of_unique (H i) (fun c y => heldBy k y c) Contacts.Cell.date r u hr S' ?_ ?_ ?_
  · intro c hc
    obtain ⟨s, rfl⟩ := hmem c hc
    exact hmk s
  · intro y c hc c' hc' h h'
    obtain ⟨s, rfl⟩ := hmem c hc
    obtain ⟨s', rfl⟩ := hmem c' hc'
    exact huniq y s s' h h'
  · intro c hc
    obtain ⟨s, rfl⟩ := hmem c hc
    exact hone _ (hmk s)

theorem dedupe_cells_union_sub (k : Fin 3) {q : ℕ}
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
      have h1 := hleaf i (S''.map (Function.Embedding.subtype _)) (fun x hx => by
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
        exact y.2)
      refine le_trans (le_of_eq (prob_congr fun y => ?_)) (le_trans h1 (le_of_eq ?_))
      · simp
      · rw [Finset.prod_map]; rfl)
  rwa [Finset.prod_coe_sort S (fun cell => (q : ℚ) * r cell.date)] at this

theorem setrecR_one (k : Fin 3) {q : ℕ} (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (roots : ℕ → Finset Site)
    (Cls : ℕ → (Fin q → Ticket → Prop) → Prop)
    (hcls : ∀ t H, Cls t H → ∀ (S : Finset Contacts.Cell) (f : S → Fin q),
      Cls (t + 1) (fun i y => H i y ∧ ∀ κ : S, f κ = i → heldBy k y κ.1))
    (hone : ∀ t H, Cls t H → ∀ (i : Fin q) (cell : Contacts.Cell), cell.date = t →
      probability (fun y => H i y ∧ heldBy k y cell) ≤ probability (H i) * r t) :
    ∀ (n t : ℕ) (Y : Finset Site), t + n = 46 →
      BoxIH (Cls t) (fun b : Bucket q =>
          (∀ x ∈ Y ∪ roots t, Joined (Event.tapes k b) n t x) ∧ FutRoots k roots b (t + 1))
        (fun _ => VrecR (q : ℚ) r roots n t Y) := by
  have hq : (0 : ℚ) ≤ q := Nat.cast_nonneg _
  intro n
  induction n with
  | zero =>
    intro t Y ht H hH
    have h46 : t = 46 := by omega
    subst h46
    have hn : BoxIH (fun _ : Fin q → Ticket → Prop => True) (fun _ : Bucket q => True)
        (fun _ => (1 : ℚ)) := by
      intro H' _
      show probability (fun b : Bucket q => history H' b ∧ True) ≤ probability (history H') * 1
      rw [mul_one]
      exact le_of_eq (prob_congr fun b => (and_true _).to_iff)
    have key := dedupe_cells_union_sub k (fun _ => True) (fun _ => True) 1 (by norm_num) hn H
      ((Y ∪ roots 46).image (Contacts.Cell.vis 46)) r (fun f => trivial)
      (fun i S' hS' => leaf_image k H i r 46 (hr 46) (Contacts.Cell.vis 46) (fun _ => rfl)
        (fun y s s' h h' => vis_unique k y 46 s s' h h') (hone 46 H hH i) _ S' hS')
    have hiff : ∀ b : Bucket q,
        ((∀ x ∈ Y ∪ roots 46, Joined (Event.tapes k b) 0 46 x) ∧ FutRoots k roots b (46 + 1)) ↔
        ((∀ cell ∈ (Y ∪ roots 46).image (Contacts.Cell.vis 46),
            cell.holds (Event.tapes k b)) ∧ True) := by
      intro b
      constructor
      · rintro ⟨h, _⟩
        refine ⟨fun cell hc => ?_, trivial⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
        exact h x hx
      · rintro ⟨h, _⟩
        exact ⟨fun x hx => h _ (Finset.mem_image_of_mem _ hx), Fut_nil k roots b _ (by omega)⟩
    calc probability (fun b : Bucket q => history H b ∧
          ((∀ x ∈ Y ∪ roots 46, Joined (Event.tapes k b) 0 46 x) ∧ FutRoots k roots b (46 + 1)))
        = probability (fun b : Bucket q => history H b ∧
            ((∀ cell ∈ (Y ∪ roots 46).image (Contacts.Cell.vis 46),
              cell.holds (Event.tapes k b)) ∧ True)) :=
          prob_congr fun b => and_congr_right fun _ => hiff b
      _ ≤ probability (history H) * ((∏ cell ∈ (Y ∪ roots 46).image (Contacts.Cell.vis 46),
            ((q : ℚ) * r cell.date)) * 1) := key
      _ = probability (history H) * VrecR (q : ℚ) r roots 0 46 Y := by
          rw [mul_one, prod_vis]
          rfl
  | succ n ih =>
    intro t Y ht H hH
    set Z := Y ∪ roots t with hZ
    set K := kids Z with hK
    have e46 : 46 - (t + 1) = n := by omega
    have hjoin : ∀ (A : Finset Site) (b : Bucket q),
        (((∀ x ∈ K \ A ∪ roots (t + 1), Joined (Event.tapes k b) n (t + 1) x) ∧
            FutRoots k roots b (t + 1 + 1))) ↔
          ((∀ c ∈ K \ A, Joined (Event.tapes k b) n (t + 1) c) ∧ FutRoots k roots b (t + 1)) := by
      intro A b
      have hF := Fut_succ k roots b (t + 1) (by omega)
      rw [e46] at hF
      rw [hF]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun c hc => h1 c (Finset.mem_union_left _ hc),
          fun x hx => h1 x (Finset.mem_union_right _ hx), h2⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun x hx => ?_, h3⟩
        rcases Finset.mem_union.mp hx with h | h
        · exact h1 x h
        · exact h2 x h
    have hmain : probability (fun b : Bucket q => history H b ∧
          ((∀ x ∈ Z, Joined (Event.tapes k b) (n + 1) t x) ∧ FutRoots k roots b (t + 1))) ≤
        ∑ A : ↥K.powerset, probability (fun b : Bucket q => history H b ∧
          ((∀ cell ∈ A.1.image (Contacts.Cell.sent t), cell.holds (Event.tapes k b)) ∧
            ((∀ c ∈ K \ A.1, Joined (Event.tapes k b) n (t + 1) c) ∧
              FutRoots k roots b (t + 1)))) := by
      refine prob_le_sum _ _ ?_
      rintro b ⟨hb, hj, hf⟩
      refine ⟨⟨K.filter (fun c => Sent (Event.tapes k b) t c), by
        rw [Finset.mem_powerset]; exact Finset.filter_subset _ _⟩, hb, ?_, ?_, hf⟩
      · intro cell hc
        obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hc
        exact (Finset.mem_filter.mp hc').2
      · intro c hc
        obtain ⟨hcK, hcA⟩ := Finset.mem_sdiff.mp hc
        have h1 := (ev_succ (Event.tapes k b) n t Z).mp hj c hcK
        rcases h1 with h1 | h1
        · exact h1
        · exact absurd (Finset.mem_filter.mpr ⟨hcK, h1⟩) hcA
    have hterm : ∀ A : ↥K.powerset, probability (fun b : Bucket q => history H b ∧
          ((∀ cell ∈ A.1.image (Contacts.Cell.sent t), cell.holds (Event.tapes k b)) ∧
            ((∀ c ∈ K \ A.1, Joined (Event.tapes k b) n (t + 1) c) ∧
              FutRoots k roots b (t + 1)))) ≤
        probability (history H) * (((q : ℚ) * r t) ^ A.1.card *
          VrecR (q : ℚ) r roots n (t + 1) (K \ A.1)) := by
      intro A
      have hnext := boxIH_congr (ih (t + 1) (K \ A.1) (by omega)) (fun b => hjoin A.1 b)
      have key := dedupe_cells_union_sub k (Cls (t + 1)) _
        (VrecR (q : ℚ) r roots n (t + 1) (K \ A.1))
        (VrecR_nonneg (q : ℚ) hq r hr roots n (t + 1) _)
        hnext H (A.1.image (Contacts.Cell.sent t)) r
        (fun f => hcls t H hH _ f)
        (fun i S' hS' => leaf_image k H i r t (hr t) (Contacts.Cell.sent t) (fun _ => rfl)
          (fun y s s' h h' => sent_unique k y t s s' h h') (hone t H hH i) _ S' hS')
      rwa [prod_sent] at key
    calc probability (fun b : Bucket q => history H b ∧
          ((∀ x ∈ Z, Joined (Event.tapes k b) (n + 1) t x) ∧ FutRoots k roots b (t + 1)))
        ≤ ∑ A : ↥K.powerset, probability (history H) * (((q : ℚ) * r t) ^ A.1.card *
            VrecR (q : ℚ) r roots n (t + 1) (K \ A.1)) :=
          le_trans hmain (Finset.sum_le_sum fun A _ => hterm A)
      _ = probability (history H) * VrecR (q : ℚ) r roots (n + 1) t Y := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_coe_sort K.powerset
            (fun A => ((q : ℚ) * r t) ^ A.card * VrecR (q : ℚ) r roots n (t + 1) (K \ A))


#print axioms leaf_image
#print axioms dedupe_cells_union_sub
#print axioms setrecR_one
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
