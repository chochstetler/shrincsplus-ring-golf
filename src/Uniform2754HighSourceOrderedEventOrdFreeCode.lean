import Uniform2754HighSourceOrderedEventOrdFreeTree
/-!
The candidate code of a free pair (amine, for Dan's Step 3 count).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`free_pair_code L` : for a site `L` there is a set `C` of at most `12` pairs `(y, q)` of sites such that EVERY free antipodal pair `{y, sh y}` with parents `p` (`step p b = y`)
and `p'` (`step p' b' = sh y`) one of which is `L` has `(y, the other parent) ∈ C`.  Count: `L` parent of `y` gives `y = step L b` (2) and `p' ∈ ` the 3 sites of `antiOff_three_sites`;
`L` parent of `sh y` gives `y = unsh (step L b')` (2) and `p ∈` the 3 sites with `AntiOff p L` (`antiOff_rev_three`): `2 * 3 + 2 * 3 = 12` candidates.
Helpers: `unsh`, `zc_unsh`, `unsh_sh`, `antiOff_rev_three`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- the inverse of `sh` on residues -/
def unsh (z : Site) : Site := ⟨(z.val + 1025) % 2049, Nat.mod_lt _ (by norm_num)⟩

theorem zc_unsh (z : Site) : zc (unsh z) = zc z + 1025 := by
  show ((((z.val + 1025) % 2049 : ℕ)) : ZMod 2049) = (z.val : ZMod 2049) + 1025
  rw [ZMod.natCast_mod]
  simp

theorem unsh_sh (y : Site) : unsh (sh y) = y := by
  apply zc_inj
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  rw [zc_unsh, sh_zc]
  linear_combination h0

theorem antiOff_rev_three (L : Site) :
    ∃ S : Finset Site, S.card ≤ 3 ∧ ∀ p, AntiOff p L → p ∈ S := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  refine ⟨{⟨(L.val + 1537) % 2049, Nat.mod_lt _ (by norm_num)⟩,
      ⟨(L.val + 512) % 2049, Nat.mod_lt _ (by norm_num)⟩,
      ⟨(L.val + 513) % 2049, Nat.mod_lt _ (by norm_num)⟩}, Finset.card_le_three, ?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases antiOff_zc hp with hz | hz | hz
  · left
    apply zc_inj
    show zc p = ((((L.val + 1537) % 2049 : ℕ)) : ZMod 2049)
    rw [ZMod.natCast_mod]
    push_cast
    have : zc L = (L.val : ZMod 2049) := rfl
    linear_combination -hz - h0 + this
  · right; left
    apply zc_inj
    show zc p = ((((L.val + 512) % 2049 : ℕ)) : ZMod 2049)
    rw [ZMod.natCast_mod]
    push_cast
    have : zc L = (L.val : ZMod 2049) := rfl
    linear_combination -hz - h0 + this
  · right; right
    apply zc_inj
    show zc p = ((((L.val + 513) % 2049 : ℕ)) : ZMod 2049)
    rw [ZMod.natCast_mod]
    push_cast
    have : zc L = (L.val : ZMod 2049) := rfl
    linear_combination -hz - h0 + this

theorem free_pair_code (L : Site) :
    ∃ C : Finset (Site × Site), C.card ≤ 12 ∧
      ∀ (y p p' : Site) (b b' : Bool), step p b = y → step p' b' = sh y → (p = L ∨ p' = L) →
        (y, if p = L then p' else p) ∈ C := by
  obtain ⟨S1, hS1c, hS1⟩ := antiOff_three_sites L
  obtain ⟨S2, hS2c, hS2⟩ := antiOff_rev_three L
  have hbool : (Finset.univ : Finset Bool).card = 2 := by simp
  have c1 : ((Finset.univ.image (fun b : Bool => step L b)) ×ˢ S1).card ≤ 6 := by
    rw [Finset.card_product]
    have h1 : (Finset.univ.image fun b : Bool => step L b).card ≤ 2 :=
      Finset.card_image_le.trans (le_of_eq hbool)
    calc _ ≤ 2 * 3 := Nat.mul_le_mul h1 hS1c
      _ = 6 := rfl
  have c2 : ((Finset.univ.image (fun b : Bool => unsh (step L b))) ×ˢ S2).card ≤ 6 := by
    rw [Finset.card_product]
    have h1 : (Finset.univ.image fun b : Bool => unsh (step L b)).card ≤ 2 :=
      Finset.card_image_le.trans (le_of_eq hbool)
    calc _ ≤ 2 * 3 := Nat.mul_le_mul h1 hS2c
      _ = 6 := rfl
  refine ⟨(Finset.univ.image (fun b : Bool => step L b)) ×ˢ S1 ∪
      (Finset.univ.image (fun b : Bool => unsh (step L b))) ×ˢ S2, ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans (by omega)
  · intro y p p' b b' hb hb' hL
    have hstep : step p' b' = sh (step p b) := by rw [hb, hb']
    have hoff : AntiOff p p' := by
      rcases antipodal_parent_offsets p p' b b' hstep with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    by_cases hp : p = L
    · rw [if_pos hp]
      subst hp
      apply Finset.mem_union_left
      rw [Finset.mem_product]
      exact ⟨Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb⟩, hS1 p' hoff⟩
    · rw [if_neg hp]
      have hp' : p' = L := hL.resolve_left hp
      subst hp'
      apply Finset.mem_union_right
      rw [Finset.mem_product]
      refine ⟨Finset.mem_image.2 ⟨b', Finset.mem_univ _, ?_⟩, hS2 p hoff⟩
      show unsh (step p' b') = y
      rw [hb', unsh_sh]

#print axioms free_pair_code
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
