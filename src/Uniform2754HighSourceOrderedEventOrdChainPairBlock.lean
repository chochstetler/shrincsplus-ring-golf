import Uniform2754HighSourceOrderedEventOrdChainInterleave
/-!
A free pair sits at two consecutive positions of the kid block (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names, imports OrdChainInterleave.

`free_pair_block` : `YA` inside `n` values `a + t`, `YB` inside `m` values `a + 1025 + t` with `n, m <= 1000`; if `y` and `sh y` are both kids of `YA ∪ YB` then there is `r <= 2 max(n, m)` with
`cc y = (2 a - 2) + r` and `cc (sh y) = (2 a - 2) + r + 1`: the pair `{y, sh y}` occupies the consecutive positions `r, r + 1` of the block of `2 max(n, m) + 2` kid values.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem free_pair_block {YA YB : Finset Site} {a : ZMod 2049} {n m : ℕ} {y : Site}
    (hA : ∀ y ∈ YA, ∃ t : ℕ, t < n ∧ cc y = a + (t : ZMod 2049))
    (hB : ∀ y ∈ YB, ∃ t : ℕ, t < m ∧ cc y = a + 1025 + (t : ZMod 2049))
    (hn : n ≤ 1000) (hm : m ≤ 1000)
    (h1 : y ∈ kids (YA ∪ YB)) (h2 : sh y ∈ kids (YA ∪ YB)) :
    ∃ r : ℕ, r ≤ 2 * max n m ∧ cc y = (2 * a - 2) + (r : ZMod 2049) ∧
      cc (sh y) = (2 * a - 2) + ((r + 1 : ℕ) : ZMod 2049) := by
  obtain ⟨r1, hr1, e1⟩ := chain_kids_interleave hA hB y h1
  obtain ⟨r2, hr2, e2⟩ := chain_kids_interleave hA hB (sh y) h2
  have hs := cc_sh y
  have key : ((((r2 : ℤ) - r1 - 1 : ℤ)) : ZMod 2049) = 0 := by
    push_cast
    linear_combination (-1) * e2 + e1 + hs
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
  have hk0 : r2 = r1 + 1 := by omega
  refine ⟨r1, by omega, e1, ?_⟩
  rw [e2, hk0]

#print axioms free_pair_block
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
