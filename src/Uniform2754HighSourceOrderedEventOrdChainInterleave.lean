import Uniform2754HighSourceOrderedEventOrdChainKids
/-!
Two parent runs at chain offset 1025 interleave their kids (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names, imports OrdChainKids.

`chain_kids_interleave` : `YA` lies in the interval of `n` values `a + t` and `YB` in the interval of `m` values `a + 1025 + t` (parent runs at chain offset 1025, the relation 512 of the sites).  Then every kid of `YA ∪ YB`
has `cc z = (2 a - 2) + r` with `r <= 2 max(n, m) + 1`: the kids of `YA` take the even offsets `0, 2, .., 2 n`, the kids of `YB` the odd offsets `1, 3, .., 2 m + 1`, so together they lie in ONE block of
consecutive values (a free run at the next date).  The offsets 1024 and 1026 are the same with `a + 1024` (even offsets shifted by `-1`, `+1`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem chain_kids_interleave {YA YB : Finset Site} {a : ZMod 2049} {n m : ℕ}
    (hA : ∀ y ∈ YA, ∃ t : ℕ, t < n ∧ cc y = a + (t : ZMod 2049))
    (hB : ∀ y ∈ YB, ∃ t : ℕ, t < m ∧ cc y = a + 1025 + (t : ZMod 2049)) :
    ∀ z ∈ kids (YA ∪ YB), ∃ r : ℕ, r ≤ 2 * max n m + 1 ∧ cc z = (2 * a - 2) + (r : ZMod 2049) := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  intro z hz
  rw [av_kids_union] at hz
  rcases Finset.mem_union.1 hz with hz | hz
  · obtain ⟨s, hs, hc⟩ := chain_kids_interval hA z hz
    refine ⟨2 * s, by omega, ?_⟩
    rw [hc]
    push_cast
    ring
  · have hB' : ∀ y ∈ YB, ∃ t : ℕ, t < m ∧ cc y = (a + 1025) + (t : ZMod 2049) := by
      intro y hy
      obtain ⟨t, ht, hc⟩ := hB y hy
      exact ⟨t, ht, by rw [hc]⟩
    obtain ⟨s, hs, hc⟩ := chain_kids_interval hB' z hz
    refine ⟨2 * s + 1, by omega, ?_⟩
    rw [hc]
    push_cast
    linear_combination 1 * h0

#print axioms chain_kids_interleave
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
