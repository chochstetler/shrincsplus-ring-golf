import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
Kids of an interval in chain coordinates (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names, imports OrdChainCoord.

`chain_kids_interval` : if every site `y` of `Y` has chain coordinate `cc y = a + t` with `t < n` (an interval of `n` consecutive values), then every kid `z` of `Y` has `cc z = 2 a + 2 s - 2` for some `s <= n`:
the kids of an interval of `n` values are among the `n + 1` values `2a - 2, 2a, ..., 2a + 2n - 2` (every other value).
`chain_kids_card_le` : so a set `Y` inside such an interval has at most `n + 1` kids.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem chain_kids_interval {Y : Finset Site} {a : ZMod 2049} {n : ℕ}
    (hY : ∀ y ∈ Y, ∃ t : ℕ, t < n ∧ cc y = a + (t : ZMod 2049)) :
    ∀ z ∈ kids Y, ∃ s : ℕ, s ≤ n ∧ cc z = 2 * a + 2 * (s : ZMod 2049) - 2 := by
  intro z hz
  obtain ⟨y, hy, b, rfl⟩ := (mem_kids _ _).1 hz
  obtain ⟨t, ht, hc⟩ := hY y hy
  rw [cc_step, hc]
  cases b
  · refine ⟨t + 1, by omega, ?_⟩
    simp only [Bool.toNat_false, Nat.cast_zero]
    push_cast
    ring
  · refine ⟨t, by omega, ?_⟩
    simp only [Bool.toNat_true, Nat.cast_one]
    ring

theorem chain_kids_card_le {Y : Finset Site} {a : ZMod 2049} {n : ℕ}
    (hY : ∀ y ∈ Y, ∃ t : ℕ, t < n ∧ cc y = a + (t : ZMod 2049)) (hn : n + 1 ≤ 2049) (hn2 : 2 * n + 2 ≤ 2049) :
    (kids Y).card ≤ n + 1 := by
  classical
  have hmap : ∀ z ∈ kids Y, z ∈ (Finset.range (n + 1)).image
      (fun s : ℕ => if h : ∃ w : Site, cc w = 2 * a + 2 * (s : ZMod 2049) - 2 then h.choose else (⟨0, by norm_num⟩ : Site)) := by
    intro z hz
    obtain ⟨s, hs, hcz⟩ := chain_kids_interval hY z hz
    refine Finset.mem_image.2 ⟨s, Finset.mem_range.2 (by omega), ?_⟩
    have hex : ∃ w : Site, cc w = 2 * a + 2 * (s : ZMod 2049) - 2 := ⟨z, hcz⟩
    rw [dif_pos hex]
    exact cc_inj (hex.choose_spec.trans hcz.symm)
  exact (Finset.card_le_card (fun z hz => hmap z hz)).trans
    (Finset.card_image_le.trans (by simp))

#print axioms chain_kids_interval
#print axioms chain_kids_card_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
