import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
A run is exactly a block of chain coordinates (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names, imports OrdChainCoord.

`run_cc_iff` : `z ∈ avIvl x l ∪ avIvl (sh x) l  <->  ∃ t < 2 l, cc z = cc x + 1 - t` (OrdChainCoord `run_cc` is the forward direction).  So in chain coordinates a run of `l` sites per copy is exactly
the block of `2 l` consecutive values `cc x + 1, cc x, ..., cc x + 2 - 2 l`.
`run_cc_card` is not repeated here: for `l <= 1024` the run has `2 l` sites (OrdRunCard).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem run_cc_iff {x z : Site} {l : ℕ} :
    z ∈ avIvl x l ∪ avIvl (sh x) l ↔ ∃ t : ℕ, t < 2 * l ∧ cc z = cc x + 1 - (t : ZMod 2049) := by
  constructor
  · exact run_cc
  · rintro ⟨t, ht, hz⟩
    rcases Nat.even_or_odd' t with ⟨i, hi | hi⟩
    · -- t = 2 i: the antipode copy, index i
      have hil : i < l := by omega
      let y : Site := ⟨((sh x).val + i) % 2049, Nat.mod_lt _ (by norm_num)⟩
      have hy : y ∈ avIvl (sh x) l := mem_avIvl.2 ⟨i, hil, rfl⟩
      have hzy : zc y = zc (sh x) + (i : ZMod 2049) := zc_of_val rfl
      have hs := cc_sh x
      have : cc y = cc z := by
        unfold cc at hs hz ⊢
        rw [hzy, hz, hi]
        push_cast
        linear_combination hs
      rw [cc_inj this.symm]
      exact Finset.mem_union_right _ hy
    · -- t = 2 i + 1: the plain copy, index i
      have hil : i < l := by omega
      let y : Site := ⟨(x.val + i) % 2049, Nat.mod_lt _ (by norm_num)⟩
      have hy : y ∈ avIvl x l := mem_avIvl.2 ⟨i, hil, rfl⟩
      have hzy : zc y = zc x + (i : ZMod 2049) := zc_of_val rfl
      have : cc y = cc z := by
        unfold cc at hz ⊢
        rw [hzy, hz, hi]
        push_cast
        ring
      rw [cc_inj this.symm]
      exact Finset.mem_union_left _ hy

#print axioms run_cc_iff
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
