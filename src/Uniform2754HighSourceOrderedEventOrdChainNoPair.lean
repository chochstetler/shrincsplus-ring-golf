import Uniform2754HighSourceOrderedEventOrdChainKids
/-!
One parent run gives no antipodal pair of kids, in chain coordinates (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names, imports OrdChainKids.

`chain_kids_no_pair` : `Y` inside `n <= 1000` consecutive chain values `a + t`.  Then there is no `y` with `y` and `sh y` both kids of `Y`: the kids of `Y` sit at the even offsets `2a - 2 + 2 s`, while `cc (sh y) = cc y + 1`
needs an odd step, and `2 n + 1 < 2049` rules out the wrap-around.  This is the chain-coordinate proof of `run_kids_no_antipodal` (OrdAntiGeom), and the reason a free pair needs two distinct parent runs.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem chain_kids_no_pair {Y : Finset Site} {a : ZMod 2049} {n : ℕ}
    (hY : ∀ y ∈ Y, ∃ t : ℕ, t < n ∧ cc y = a + (t : ZMod 2049)) (hn : n ≤ 1000) {y : Site}
    (h1 : y ∈ kids Y) (h2 : sh y ∈ kids Y) : False := by
  obtain ⟨s1, hs1, e1⟩ := chain_kids_interval hY y h1
  obtain ⟨s2, hs2, e2⟩ := chain_kids_interval hY (sh y) h2
  have hs := cc_sh y
  have key : (((2 * (s2 : ℤ) - 2 * s1 - 1 : ℤ)) : ZMod 2049) = 0 := by
    push_cast
    linear_combination (-1) * e2 + e1 + hs
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
  omega

#print axioms chain_kids_no_pair
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
