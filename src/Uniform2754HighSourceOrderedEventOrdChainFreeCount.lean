import Uniform2754HighSourceOrderedEventOrdChainKids
/-!
How long can a free run be? (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names, imports OrdChainKids.

`chain_two_runs_kids_card` : `YA` inside `n` consecutive chain values and `YB` inside `m` consecutive values, `2 n + 2 <= 2049`, `2 m + 2 <= 2049`: the kids of `YA ∪ YB` number at most `(n + 1) + (m + 1)`.
`free_run_len_le` : a set `Z` of sites that are all kids of `Y ⊆ YA ∪ YB` (a free run drawn from two parent runs) has at most `n + m + 2` sites, so a free run of `k` sites needs parent runs of total length `n + m >= k - 2`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem chain_two_runs_kids_card {YA YB : Finset Site} {a b : ZMod 2049} {n m : ℕ}
    (hA : ∀ y ∈ YA, ∃ t : ℕ, t < n ∧ cc y = a + (t : ZMod 2049))
    (hB : ∀ y ∈ YB, ∃ t : ℕ, t < m ∧ cc y = b + (t : ZMod 2049))
    (hn : 2 * n + 2 ≤ 2049) (hm : 2 * m + 2 ≤ 2049) :
    (kids (YA ∪ YB)).card ≤ (n + 1) + (m + 1) := by
  rw [av_kids_union]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (chain_kids_card_le hA (by omega) hn) (chain_kids_card_le hB (by omega) hm))

theorem free_run_len_le {YA YB Y Z : Finset Site} {a b : ZMod 2049} {n m : ℕ}
    (hA : ∀ y ∈ YA, ∃ t : ℕ, t < n ∧ cc y = a + (t : ZMod 2049))
    (hB : ∀ y ∈ YB, ∃ t : ℕ, t < m ∧ cc y = b + (t : ZMod 2049))
    (hn : 2 * n + 2 ≤ 2049) (hm : 2 * m + 2 ≤ 2049)
    (hY : Y ⊆ YA ∪ YB) (hZ : Z ⊆ kids Y) : Z.card ≤ n + m + 2 := by
  have h1 := chain_two_runs_kids_card hA hB hn hm
  have h2 : (kids Y).card ≤ (kids (YA ∪ YB)).card := Finset.card_le_card (av_kids_mono hY)
  have h3 : Z.card ≤ (kids Y).card := Finset.card_le_card hZ
  omega

#print axioms chain_two_runs_kids_card
#print axioms free_run_len_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
