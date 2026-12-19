import Uniform2754HighSourceOrderedEventOrdParentWindow
/-!
Closure step of the root-facing potential (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`Meet S ρ`     : the set `S` of sites meets the region `ρ` (a set of chain values): some `x ∈ S` has `cc x ∈ ρ`.
`Par ρ`        : the parent values of `ρ`: `1025 c` and `1025 c + 1` for `c ∈ ρ` (a site `c` has the parents `c/2` and `c/2 + 1`).
`meet_par`     : if `S' ⊆ kids S` and `S'` meets `ρ`, then `S` meets `Par ρ` (a kid in a region has a parent in the parent region).
`ParN k ρ`, `DescSet S k` : `k`-fold parent region and `k`-fold kid set; `meet_parN` : `DescSet S k` meets `ρ` gives `S` meets `ParN k ρ`.
This is the closure step: a next slice meeting a level-`k` region forces the current slice to meet the level-`k + 1` parent regions.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def Meet (S : Finset Site) (ρ : Finset (ZMod 2049)) : Prop := ∃ x ∈ S, cc x ∈ ρ

def Par (ρ : Finset (ZMod 2049)) : Finset (ZMod 2049) :=
  ρ.image (fun c => 1025 * c) ∪ ρ.image (fun c => 1025 * c + 1)

theorem meet_par {S S' : Finset Site} {ρ : Finset (ZMod 2049)} (hS : S' ⊆ kids S) (h : Meet S' ρ) :
    Meet S (Par ρ) := by
  obtain ⟨z, hz, hcz⟩ := h
  obtain ⟨x, hx, b, rfl⟩ := (mem_kids _ _).1 (hS hz)
  refine ⟨x, hx, ?_⟩
  have e := cc_parent (y := x) (z := step x b) (b := b) rfl
  unfold Par
  cases b
  · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨cc (step x false), hcz, ?_⟩)
    simp only [Bool.toNat_false, Nat.cast_zero, add_zero] at e
    exact e.symm
  · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨cc (step x true), hcz, ?_⟩)
    simp only [Bool.toNat_true, Nat.cast_one] at e
    exact e.symm

def ParN : ℕ → Finset (ZMod 2049) → Finset (ZMod 2049)
  | 0, ρ => ρ
  | k + 1, ρ => ParN k (Par ρ)

def DescSet (S : Finset Site) : ℕ → Finset Site
  | 0 => S
  | k + 1 => kids (DescSet S k)

theorem meet_parN (S : Finset Site) (k : ℕ) : ∀ (ρ : Finset (ZMod 2049)), Meet (DescSet S k) ρ → Meet S (ParN k ρ) := by
  induction k with
  | zero => intro ρ h; simpa [DescSet, ParN] using h
  | succ k ih =>
    intro ρ h
    exact ih (Par ρ) (meet_par (S := DescSet S k) (S' := DescSet S (k + 1)) (Finset.Subset.refl _) h)

#print axioms meet_par
#print axioms meet_parN
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
