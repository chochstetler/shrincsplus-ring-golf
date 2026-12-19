import Uniform2754HighSourceOrderedEventOrdParentWindowIter
/-!
The level-`k` windows have at most three sites (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`wd_le_three`            : `n <= 3` gives `wd n k <= 3` for every `k` (the width recursion `n -> (n - 1)/2 + 2` keeps `3` fixed).
`wd_four_le_three`       : `n <= 4` and `1 <= k` give `wd n k <= 3`.
`desc_parent_windows_three` : the `k`-fold parents (`k >= 1`) of a window of at most `4` consecutive chain values lie in at most `2^k` windows of at most `3` consecutive sites.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem wd_le_three : ∀ (k n : ℕ), n ≤ 3 → wd n k ≤ 3 := by
  intro k
  induction k with
  | zero => intro n hn; simpa [wd] using hn
  | succ k ih =>
    intro n hn
    simp only [wd]
    exact ih _ (by omega)

theorem wd_four_le_three (k n : ℕ) (hn : n ≤ 4) (hk : 1 ≤ k) : wd n k ≤ 3 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [wd]
  exact wd_le_three k' _ (by omega)

theorem desc_parent_windows_three {y z : Site} {n t k : ℕ} {c0 : ZMod 2049} (hn : n ≤ 4) (hk : 1 ≤ k)
    (ht : t < n) (hz : cc z = c0 + (t : ZMod 2049)) (h : Desc y k z) :
    ∃ w ∈ Shifts k, ∃ i : ℕ, i < 3 ∧ cc y = 1025 ^ k * c0 + w + (i : ZMod 2049) := by
  obtain ⟨w, hw, i, hi, e⟩ := desc_parent_windows k ht hz h
  exact ⟨w, hw, i, lt_of_lt_of_le hi (wd_four_le_three k n hn hk), e⟩

#print axioms wd_le_three
#print axioms wd_four_le_three
#print axioms desc_parent_windows_three
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
