import Uniform2754HighSourceOrderedEventOrdMeetPar
import Uniform2754HighSourceOrderedEventNormRec
/-!
Size and monotonicity of the `k`-fold kid set (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`descSet_mono` : `S ⊆ T` gives `DescSet S k ⊆ DescSet T k`.
`descSet_card_le` : `(DescSet S k).card <= 2^k * S.card` (from `card_kids_le`, doubling at each step).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem descSet_mono (k : ℕ) : ∀ {S T : Finset Site}, S ⊆ T → DescSet S k ⊆ DescSet T k := by
  induction k with
  | zero => intro S T h; simpa [DescSet] using h
  | succ k ih =>
    intro S T h z hz
    simp only [DescSet] at hz ⊢
    obtain ⟨y, hy, b, rfl⟩ := (mem_kids _ _).1 hz
    exact (mem_kids _ _).2 ⟨y, ih h hy, b, rfl⟩

theorem descSet_card_le (S : Finset Site) (k : ℕ) : (DescSet S k).card ≤ 2 ^ k * S.card := by
  induction k with
  | zero => simp [DescSet]
  | succ k ih =>
    show (kids (DescSet S k)).card ≤ 2 ^ (k + 1) * S.card
    have h1 := card_kids_le (DescSet S k)
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h2]
    calc (kids (DescSet S k)).card ≤ 2 * (DescSet S k).card := h1
      _ ≤ 2 * (2 ^ k * S.card) := Nat.mul_le_mul_left _ ih
      _ = 2 * 2 ^ k * S.card := by ring

#print axioms descSet_mono
#print axioms descSet_card_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
