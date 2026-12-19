import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
Free pairs in chain coordinates (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names, imports OrdChainCoord.

`antiOff_cc` : `AntiOff p p'` gives `cc p' = cc p + 1025`, `cc p + 1024` or `cc p + 1026` (the offsets 512, 1537, 1536 of the sites become `1025, 1024, 1026` in `v = -2 * site`: the parents of an antipodal pair of kids sit about half a cycle apart).
`free_pair_cc` : `step p b = y` and `step p' b' = sh y` give `cc p' = cc p + 1025 + (b' - b)`, `b' - b ∈ {-1, 0, 1}`: the kid values are `2 cc p - 2 b` and one more, i.e. the two parent runs interleave their kids (offset `1024` or `1025`, as in the gas of intervals).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem antiOff_cc {p p' : Site} (h : AntiOff p p') :
    cc p' = cc p + 1025 ∨ cc p' = cc p + 1024 ∨ cc p' = cc p + 1026 := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  rcases antiOff_zc h with hz | hz | hz
  · left
    unfold cc
    rw [hz]
    linear_combination (-1) * h0
  · right; left
    unfold cc
    rw [hz]
    linear_combination (-2) * h0
  · right; right
    unfold cc
    rw [hz]
    linear_combination (-2) * h0

theorem free_pair_cc {p p' y : Site} {b b' : Bool} (hb : step p b = y) (hb' : step p' b' = sh y) :
    cc p' = cc p + 1025 + (((b'.toNat : ℕ) : ZMod 2049) - ((b.toNat : ℕ) : ZMod 2049)) := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  have e1 := cc_step p b
  have e2 := cc_step p' b'
  have e3 := cc_sh y
  rw [hb] at e1
  rw [hb'] at e2
  linear_combination 1025 * e1 - 1025 * e2 + 1025 * e3 +
    (-(cc p' - cc p - ((b'.toNat : ℕ) : ZMod 2049) + ((b.toNat : ℕ) : ZMod 2049))) * h0

/-- In chain coordinates the three kids of the pair `{y, sh y}` are the values `2 v - 2`, `2 v`, `2 v + 2` (`v = cc y`): every other value, so with their antipodes (`+ 1`) they fill the six consecutive values `2 v - 2, ..., 2 v + 3`: the 6-chain. -/
theorem pair_kids_cc (y z : Site) (hz : z ∈ kids ({y, sh y} : Finset Site)) :
    cc z = 2 * cc y - 2 ∨ cc z = 2 * cc y ∨ cc z = 2 * cc y + 2 := by
  obtain ⟨x, hx, b, rfl⟩ := (mem_kids _ _).1 hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rw [cc_step]
  rcases hx with rfl | rfl
  · cases b
    · right; left; simp
    · left; simp
  · rw [cc_sh]
    cases b
    · right; right; simp only [Bool.toNat_false, Nat.cast_zero]; ring
    · right; left; simp only [Bool.toNat_true, Nat.cast_one]; ring

#print axioms antiOff_cc
#print axioms free_pair_cc
#print axioms pair_kids_cc
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
