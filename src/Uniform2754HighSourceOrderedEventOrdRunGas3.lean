import Uniform2754HighSourceOrderedEventOrdRunGas
/-!
The run gas on one block, with its prefactor (danieljperry-c1).  DRAFT, stub-checked (appended to OrdRunGas; not built in
the chain).  No `sorry`.  Additive, new names.  No blanket Mathlib import (inherits the imports of OrdRunGas).

`one_le_Zrun`   : the partition function is at least 1.
`Zrun_block_le` : on a block of `c` available sites, `Zrun <= 1 + A * (lam^c - 1)` whenever `lam - kap <= A` and
`kap * (lam - kap) <= A * (lam - 1)` (so `A` about `kap (lam - kap) / (lam - 1)`, roughly 0.12 at dates 10 to 12).
This is the slack of the run gas: the part of the block sum that depends on the block is `A lam^c`, not `lam^c`.
It is what pays an uncredited factor `Xi` on a block that meets the root-facing window of the next date (`Xi * A <= 1`
up to the `Lam / lam` factors of the runs).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem one_le_Zrun {u kap : ℚ} (hu : 0 ≤ u) (hk : 0 ≤ kap) :
    ∀ (l : List Bool) (prev : Bool), 1 ≤ Zrun u kap l prev := by
  intro l
  induction l with
  | nil => intro prev; simp [Zrun]
  | cons a l ih =>
    intro prev
    simp only [Zrun]
    have h1 := ih false
    have h2 := Zrun_nonneg hu hk l true
    have h3 : 0 ≤ (if a then (if prev then kap else u * kap) * Zrun u kap l true else 0) := by
      split_ifs <;> positivity
    linarith

/-- **Block bound with prefactor.**  On a block of `c` available sites the gas costs at most
`1 + A * (lam^c - 1)`: the empty configuration, plus the prefactor `A` (about `kap (lam - kap) / (lam - 1)`,
small) times the growth. -/
theorem Zrun_block_le {u kap lam A : ℚ} (hu : 0 ≤ u) (hk : 0 ≤ kap) (hkl : kap < lam) (h1 : 1 < lam)
    (hroot : u * kap ≤ (lam - 1) * (lam - kap))
    (hA1 : lam - kap ≤ A) (hA2 : kap * (lam - kap) ≤ A * (lam - 1)) :
    ∀ c : ℕ, Zrun u kap (List.replicate c true) false ≤ 1 + A * (lam ^ c - 1) ∧
      (lam - kap) * (Zrun u kap (List.replicate c true) true - 1) ≤ A * (lam ^ c - 1) := by
  intro c
  induction c with
  | zero => simp [Zrun]
  | succ c ih =>
    obtain ⟨hE, hO⟩ := ih
    have hd : 0 < lam - kap := by linarith
    have hO1 := one_le_Zrun hu hk (List.replicate c true) true
    have hpc : 1 ≤ lam ^ c := one_le_pow₀ h1.le
    have hA0 : 0 ≤ A := by linarith
    simp only [List.replicate_succ, Zrun, if_true, Bool.false_eq_true, if_false]
    rw [pow_succ]
    set E := Zrun u kap (List.replicate c true) false with hEdef
    set O := Zrun u kap (List.replicate c true) true with hOdef
    constructor
    · -- E' - 1 = (E - 1) + u kap + u kap (O - 1)
      have h2 : u * kap * (O - 1) ≤ (lam - 1) * (lam - kap) * (O - 1) :=
        mul_le_mul_of_nonneg_right hroot (by linarith)
      have h3 : (lam - 1) * ((lam - kap) * (O - 1)) ≤ (lam - 1) * (A * (lam ^ c - 1)) :=
        mul_le_mul_of_nonneg_left hO (by linarith)
      have h4 : (lam - 1) * (lam - kap) ≤ (lam - 1) * A :=
        mul_le_mul_of_nonneg_left hA1 (by linarith)
      nlinarith
    · -- (lam - kap)(O' - 1) = (lam - kap)(E - 1) + (lam - kap) kap + kap (lam - kap)(O - 1)
      have h2 : (lam - kap) * (E - 1) ≤ (lam - kap) * (A * (lam ^ c - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hd.le
      have h3 : kap * ((lam - kap) * (O - 1)) ≤ kap * (A * (lam ^ c - 1)) :=
        mul_le_mul_of_nonneg_left hO hk
      nlinarith

#print axioms Zrun_block_le
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
