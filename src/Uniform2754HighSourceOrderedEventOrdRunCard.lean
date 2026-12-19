import Uniform2754HighSourceOrderedEventOrdAvail
/-!
Exact size of a run (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names, imports only OrdAvail.

`avIvl_card` : for `l <= 2049` the interval `avIvl x l` has exactly `l` sites (OrdAvail has only `<= l`).
`avIvl_disjoint_sh` : for `l <= 1024` the interval and its antipode copy `avIvl (sh x) l` are disjoint.
`run_card` : so the run `avIvl x l ∪ avIvl (sh x) l` has exactly `2 l` sites for `l <= 1024`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem avIvl_card (x : Site) {l : ℕ} (hl : l ≤ 2049) : (avIvl x l).card = l := by
  unfold avIvl
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have h := congrArg Fin.val hij
  simp only at h
  have := x.isLt
  omega

theorem avIvl_disjoint_sh (x : Site) {l : ℕ} (hl : l ≤ 1024) : Disjoint (avIvl x l) (avIvl (sh x) l) := by
  rw [Finset.disjoint_left]
  intro c h1 h2
  obtain ⟨i, hi, e1⟩ := mem_avIvl.1 h1
  obtain ⟨j, hj, e2⟩ := mem_avIvl.1 h2
  have hs : (sh x).val = (x.val + 1024) % 2049 := rfl
  rw [hs, Nat.mod_add_mod] at e2
  have := x.isLt
  omega

theorem run_card (x : Site) {l : ℕ} (hl : l ≤ 1024) :
    (avIvl x l ∪ avIvl (sh x) l).card = 2 * l := by
  rw [Finset.card_union_of_disjoint (avIvl_disjoint_sh x hl), avIvl_card x (by omega), avIvl_card (sh x) (by omega)]
  ring

#print axioms avIvl_card
#print axioms avIvl_disjoint_sh
#print axioms run_card
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
