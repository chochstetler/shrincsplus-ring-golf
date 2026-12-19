import Uniform2754HighSourceOrderedEventOrdParentWindowGen
import Uniform2754HighSourceOrderedEventOrdSeparation
/-!
Level-`k` regions (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`Shifts k`            : the set of window shifts after `k` parent steps: `Shifts 0 = {0}`, `Shifts (k + 1) = Shifts k ∪ (Shifts k + 1025^(k+1))`; `shifts_card` : at most `2^k` of them.
`wd n k`              : the window width after `k` parent steps, `wd n 0 = n`, `wd n (k + 1) = wd ((n - 1)/2 + 2) k`.
`desc_parent_windows` : if `z` is a depth-`k` descendant of `y` (`Desc y k z`) and `cc z = c0 + t`, `t < n`, then `cc y = 1025^k c0 + w + i` with `w ∈ Shifts k`, `i < wd n k`:
the `k`-fold parents of a window of `n` consecutive chain values lie in at most `2^k` windows of width `wd n k` (level-`k` regions of the root-facing factor).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def Shifts : ℕ → Finset (ZMod 2049)
  | 0 => {0}
  | k + 1 => Shifts k ∪ (Shifts k).image (fun w => w + 1025 ^ (k + 1))

def wd : ℕ → ℕ → ℕ
  | n, 0 => n
  | n, k + 1 => wd ((n - 1) / 2 + 2) k

theorem shifts_card (k : ℕ) : (Shifts k).card ≤ 2 ^ k := by
  induction k with
  | zero => simp [Shifts]
  | succ k ih =>
    have h1 := Finset.card_union_le (Shifts k) ((Shifts k).image (fun w => w + 1025 ^ (k + 1)))
    have h2 : ((Shifts k).image (fun w => w + 1025 ^ (k + 1))).card ≤ (Shifts k).card :=
      Finset.card_image_le
    have h3 : Shifts (k + 1) = Shifts k ∪ (Shifts k).image (fun w => w + 1025 ^ (k + 1)) := rfl
    have h4 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h3, h4]
    omega

theorem desc_parent_windows (k : ℕ) : ∀ {y z : Site} {n t : ℕ} {c0 : ZMod 2049}, t < n →
    cc z = c0 + (t : ZMod 2049) → Desc y k z →
    ∃ w ∈ Shifts k, ∃ i : ℕ, i < wd n k ∧ cc y = 1025 ^ k * c0 + w + (i : ZMod 2049) := by
  induction k with
  | zero =>
    intro y z n t c0 ht hz h
    simp only [Desc] at h
    subst h
    refine ⟨0, by simp [Shifts], t, ht, ?_⟩
    rw [hz]
    simp
  | succ k ih =>
    intro y z n t c0 ht hz h
    obtain ⟨y', b, hy', hzs⟩ := h
    obtain ⟨i, hi, hcase⟩ := parent_window_gen ht hz hzs
    rcases hcase with h1 | h1
    · obtain ⟨w, hw, i', hi', e⟩ := ih (n := (n - 1) / 2 + 2) (t := i) (c0 := 1025 * c0) (by omega) h1 hy'
      refine ⟨w, Finset.mem_union_left _ hw, i', hi', ?_⟩
      rw [pow_succ]
      linear_combination e
    · have h2 : cc y' = (1025 * c0 + 1025) + (i : ZMod 2049) := by rw [h1]
      obtain ⟨w, hw, i', hi', e⟩ := ih (n := (n - 1) / 2 + 2) (t := i) (c0 := 1025 * c0 + 1025) (by omega) h2 hy'
      refine ⟨w + 1025 ^ (k + 1), Finset.mem_union_right _ (Finset.mem_image.2 ⟨w, hw, rfl⟩), i', hi', ?_⟩
      rw [pow_succ]
      linear_combination e

#print axioms shifts_card
#print axioms desc_parent_windows
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
