import Uniform2754HighSourceOrderedEventOrdParentWindowIter
import Uniform2754HighSourceOrderedEventOrdMeetPar
/-!
The parent regions of a window lie in the windows of `desc_parent_windows` (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`window c0 n`   : the `n` consecutive chain values `c0, c0 + 1, ..., c0 + n - 1`.
`par_window`    : `Par (window c0 n)` lies in the two windows of width `(n - 1)/2 + 2` at `1025 c0` and `1025 c0 + 1025`.
`parN_union`, `parN_mono` : `ParN` is monotone and distributes over unions (inclusion).
`parN_window`   : `x ∈ ParN k (window c0 n)` gives `w ∈ Shifts k`, `i < wd n k` with `x = 1025^k c0 + w + i`: the same windows as `desc_parent_windows`, now for the region operator `ParN` of the closure step.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def window (c0 : ZMod 2049) (n : ℕ) : Finset (ZMod 2049) :=
  (Finset.range n).image (fun t : ℕ => c0 + (t : ZMod 2049))

theorem mem_window {c0 x : ZMod 2049} {n : ℕ} :
    x ∈ window c0 n ↔ ∃ i : ℕ, i < n ∧ c0 + (i : ZMod 2049) = x := by
  simp [window]

theorem par_union (A B : Finset (ZMod 2049)) : Par (A ∪ B) = Par A ∪ Par B := by
  unfold Par
  rw [Finset.image_union, Finset.image_union]
  ext x
  simp only [Finset.mem_union]
  tauto

theorem par_mono {A B : Finset (ZMod 2049)} (h : A ⊆ B) : Par A ⊆ Par B := by
  unfold Par
  exact Finset.union_subset_union (Finset.image_subset_image h) (Finset.image_subset_image h)

theorem parN_mono (k : ℕ) : ∀ A B : Finset (ZMod 2049), A ⊆ B → ParN k A ⊆ ParN k B := by
  induction k with
  | zero => intro A B h; simpa [ParN] using h
  | succ k ih => intro A B h; exact ih _ _ (par_mono h)

theorem parN_union (k : ℕ) : ∀ A B : Finset (ZMod 2049), ParN k (A ∪ B) ⊆ ParN k A ∪ ParN k B := by
  induction k with
  | zero => intro A B; simp [ParN]
  | succ k ih =>
    intro A B
    show ParN k (Par (A ∪ B)) ⊆ ParN k (Par A) ∪ ParN k (Par B)
    rw [par_union]
    exact ih _ _

theorem par_window (c0 : ZMod 2049) (n : ℕ) :
    Par (window c0 n) ⊆ window (1025 * c0) ((n - 1) / 2 + 2) ∪ window (1025 * c0 + 1025) ((n - 1) / 2 + 2) := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  intro x hx
  unfold Par at hx
  rw [Finset.mem_union] at hx
  rcases hx with hx | hx
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨t, ht, rfl⟩ := mem_window.1 hc
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' t
    · subst hm
      refine Finset.mem_union_left _ (mem_window.2 ⟨m, by omega, ?_⟩)
      push_cast
      linear_combination (-(m : ZMod 2049)) * h0
    · subst hm
      refine Finset.mem_union_right _ (mem_window.2 ⟨m, by omega, ?_⟩)
      push_cast
      linear_combination (-(m : ZMod 2049)) * h0
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨t, ht, rfl⟩ := mem_window.1 hc
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' t
    · subst hm
      refine Finset.mem_union_left _ (mem_window.2 ⟨m + 1, by omega, ?_⟩)
      push_cast
      linear_combination (-(m : ZMod 2049)) * h0
    · subst hm
      refine Finset.mem_union_right _ (mem_window.2 ⟨m + 1, by omega, ?_⟩)
      push_cast
      linear_combination (-(m : ZMod 2049)) * h0

theorem parN_window (k : ℕ) : ∀ (c0 : ZMod 2049) (n : ℕ) (x : ZMod 2049), x ∈ ParN k (window c0 n) →
    ∃ w ∈ Shifts k, ∃ i : ℕ, i < wd n k ∧ x = 1025 ^ k * c0 + w + (i : ZMod 2049) := by
  induction k with
  | zero =>
    intro c0 n x hx
    obtain ⟨i, hi, e⟩ := mem_window.1 (by simpa [ParN] using hx)
    refine ⟨0, by simp [Shifts], i, hi, ?_⟩
    rw [← e]
    simp
  | succ k ih =>
    intro c0 n x hx
    have h1 : x ∈ ParN k (Par (window c0 n)) := hx
    have h2 := parN_mono k _ _ (par_window c0 n) h1
    have h3 := parN_union k _ _ h2
    rcases Finset.mem_union.1 h3 with h | h
    · obtain ⟨w, hw, i, hi, e⟩ := ih (1025 * c0) ((n - 1) / 2 + 2) x h
      refine ⟨w, Finset.mem_union_left _ hw, i, hi, ?_⟩
      rw [pow_succ]
      linear_combination e
    · obtain ⟨w, hw, i, hi, e⟩ := ih (1025 * c0 + 1025) ((n - 1) / 2 + 2) x h
      refine ⟨w + 1025 ^ (k + 1), Finset.mem_union_right _ (Finset.mem_image.2 ⟨w, hw, rfl⟩), i, hi, ?_⟩
      rw [pow_succ]
      linear_combination e

#print axioms par_window
#print axioms parN_window
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
