import Uniform2754HighSourceOrderedEventOrdFreeChain
/-!
Root-type chains need long runs (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`root_chain_len` : if one interval of `m` consecutive sites contains a site `p'` that is `AntiOff` (either direction) to the root of date `a + 2`, `rt path bit (a + 1)`, and a site `k'`
that is a kid of the root of date `a + 1`, `rt path bit a`, or the antipode of one, then the interval has at least `508` sites.  It is the contrapositive of `root_chain_far`
(which says `m <= 507` is impossible); so a root-type free run can chain above a root only through a run of at least 508 sites, cost `pp ^ 508`.
`root_chain_len_run` : the same for the run `avIvl x l ∪ avIvl (sh x) l` (two intervals), in the form used by `FreeRunAt`: both sites in the same one of the two intervals forces `508 <= l`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem root_chain_len (path : ℕ → Site) (bit : ℕ → Bool)
    (hp : ∀ a, path (a + 1) = step (path a) (bit a)) (a : ℕ) (c : Bool) (p' k' : Site)
    (hoff : AntiOff (rt path bit (a + 1)) p' ∨ AntiOff p' (rt path bit (a + 1)))
    (hk : k' = step (rt path bit a) c ∨ k' = sh (step (rt path bit a) c))
    (y : Site) (m : ℕ) (h1 : p' ∈ avIvl y m) (h2 : k' ∈ avIvl y m) : 508 ≤ m := by
  by_contra hlt
  exact root_chain_far path bit hp a c p' k' hoff hk y m (by omega) ⟨h1, h2⟩

theorem root_chain_len_run (path : ℕ → Site) (bit : ℕ → Bool)
    (hp : ∀ a, path (a + 1) = step (path a) (bit a)) (a : ℕ) (c : Bool) (p' k' : Site)
    (hoff : AntiOff (rt path bit (a + 1)) p' ∨ AntiOff p' (rt path bit (a + 1)))
    (hk : k' = step (rt path bit a) c ∨ k' = sh (step (rt path bit a) c))
    (x : Site) (l : ℕ)
    (h : (p' ∈ avIvl x l ∧ k' ∈ avIvl x l) ∨ (p' ∈ avIvl (sh x) l ∧ k' ∈ avIvl (sh x) l)) : 508 ≤ l := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact root_chain_len path bit hp a c p' k' hoff hk x l h1 h2
  · exact root_chain_len path bit hp a c p' k' hoff hk (sh x) l h1 h2

#print axioms root_chain_len
#print axioms root_chain_len_run
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
