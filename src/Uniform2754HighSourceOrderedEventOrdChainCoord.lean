import Uniform2754HighSourceOrderedEventOrdFreeCode
/-!
Chain coordinates `v = -2 * site` (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`cc z := -2 * zc z` in `ZMod 2049`.  `cc_sh` : `cc (sh x) = cc x + 1` (the antipode is `+1`).  `cc_step` : `cc (step x b) = 2 * cc x - 2 * b` (the kids of `v` are `2 v` and `2 v - 2`).
`cc_inj` : `cc` is injective.  `run_cc` : every site of the run `avIvl x l ∪ avIvl (sh x) l` has `cc z = cc x + 1 - t` for some `t < 2 l`, i.e. in chain coordinates the run is a block of `2 l` consecutive values
ending at `cc x + 1`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def cc (z : Site) : ZMod 2049 := -2 * zc z

theorem cc_sh (x : Site) : cc (sh x) = cc x + 1 := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  unfold cc
  rw [sh_zc]
  linear_combination (-1) * h0

theorem cc_step (x : Site) (b : Bool) : cc (step x b) = 2 * cc x - 2 * ((b.toNat : ℕ) : ZMod 2049) := by
  unfold cc
  rw [step_zc]
  ring

theorem cc_inj {x y : Site} (h : cc x = cc y) : x = y := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  apply zc_inj
  unfold cc at h
  linear_combination (-1025) * h + (-(zc x - zc y)) * h0

theorem zc_of_val {c x : Site} {i : ℕ} (hv : c.val = (x.val + i) % 2049) :
    zc c = zc x + (i : ZMod 2049) := by
  show (c.val : ZMod 2049) = (x.val : ZMod 2049) + (i : ZMod 2049)
  rw [hv, ZMod.natCast_mod]
  simp

theorem run_cc {x z : Site} {l : ℕ} (hz : z ∈ avIvl x l ∪ avIvl (sh x) l) :
    ∃ t : ℕ, t < 2 * l ∧ cc z = cc x + 1 - (t : ZMod 2049) := by
  rcases Finset.mem_union.1 hz with h | h
  · obtain ⟨i, hi, hv⟩ := mem_avIvl.1 h
    refine ⟨2 * i + 1, by omega, ?_⟩
    have := zc_of_val hv
    unfold cc
    rw [this]
    push_cast
    ring
  · obtain ⟨i, hi, hv⟩ := mem_avIvl.1 h
    refine ⟨2 * i, by omega, ?_⟩
    have := zc_of_val hv
    have hs := cc_sh x
    unfold cc at hs ⊢
    rw [this]
    push_cast
    linear_combination hs

#print axioms cc_sh
#print axioms cc_step
#print axioms cc_inj
#print axioms run_cc
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
