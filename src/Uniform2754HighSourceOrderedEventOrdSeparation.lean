import Uniform2754HighSourceOrderedEventOrdFreeCode
/-!
Separation facts of the doubling map on `Site = Fin 2049` (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

`share_kid` : two same-date sites with a common kid are equal or `1024` apart (either side): `step x b = step x' b'` gives `x' = x`, `zc x' = zc x + 1024` or `zc x' = zc x - 1024`.
`DescAt x k z` : `z` is a descendant of `x` after `k` doublings, in residue form `zc z = 2^k zc x + j`, `j < 2^k` (all `2^k` kid sequences).
`desc_disjoint_one` : for `k <= 10` the descendant sets of two sites at distance `1` are disjoint (they first meet at depth 11, `2^11 = 2048 < 2049`).
`desc_disjoint_two` : for `k <= 9` the same for distance `2`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem share_kid {x x' : Site} {b b' : Bool} (h : step x b = step x' b') :
    x' = x ∨ zc x' = zc x + 1024 ∨ zc x' = zc x - 1024 := by
  have e := congrArg zc h
  rw [step_zc, step_zc] at e
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  have hd : zc x' = zc x + 1025 * (((b.toNat : ℕ) : ZMod 2049) - ((b'.toNat : ℕ) : ZMod 2049)) := by
    linear_combination (-1025) * e + (zc x - zc x') * h0
  cases b <;> cases b' <;>
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero] at hd
  · left
    apply zc_inj
    linear_combination hd
  · right; left
    linear_combination hd - h0
  · right; right
    linear_combination hd + h0
  · left
    apply zc_inj
    linear_combination hd

def DescAt (x : Site) (k : ℕ) (z : Site) : Prop :=
  ∃ j : ℕ, j < 2 ^ k ∧ zc z = 2 ^ k * zc x + (j : ZMod 2049)

theorem sep_gen {x x' z : Site} {N D j j' : ℕ} (hND : N ≤ D) (hs : N + D ≤ 2049) (hj : j < N) (hj' : j' < N)
    (hD : (N : ZMod 2049) * (zc x' - zc x) = (D : ZMod 2049))
    (e1 : zc z = (N : ZMod 2049) * zc x + (j : ZMod 2049)) (e2 : zc z = (N : ZMod 2049) * zc x' + (j' : ZMod 2049)) : False := by
  have key : ((((j : ℤ) - j' - D : ℤ)) : ZMod 2049) = 0 := by
    push_cast
    linear_combination (-1) * e1 + e2 + hD
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
  omega

theorem desc_disjoint_one {x x' z : Site} {k : ℕ} (hk : k ≤ 10) (hδ : zc x' = zc x + 1)
    (h1 : DescAt x k z) (h2 : DescAt x' k z) : False := by
  have hp : 2 ^ k ≤ 1024 := by
    calc 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hk
      _ = 1024 := by norm_num
  obtain ⟨j, hj, e1⟩ := h1
  obtain ⟨j', hj', e2⟩ := h2
  have d1 : zc x' - zc x = 1 := by rw [hδ]; ring
  refine sep_gen (x := x) (x' := x') (z := z) (N := 2 ^ k) (D := 2 ^ k) (le_refl _) (by omega) hj hj' ?_ ?_ ?_
  · rw [d1]; ring
  · rw [e1]; push_cast; ring
  · rw [e2]; push_cast; ring

theorem desc_disjoint_two {x x' z : Site} {k : ℕ} (hk : k ≤ 9) (hδ : zc x' = zc x + 2)
    (h1 : DescAt x k z) (h2 : DescAt x' k z) : False := by
  have hp : 2 ^ k ≤ 512 := by
    calc 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hk
      _ = 512 := by norm_num
  obtain ⟨j, hj, e1⟩ := h1
  obtain ⟨j', hj', e2⟩ := h2
  have d1 : zc x' - zc x = 2 := by rw [hδ]; ring
  refine sep_gen (x := x) (x' := x') (z := z) (N := 2 ^ k) (D := 2 * 2 ^ k) (by omega) (by omega) hj hj' ?_ ?_ ?_
  · rw [d1]; push_cast; ring
  · rw [e1]; push_cast; ring
  · rw [e2]; push_cast; ring

/-- `Desc x k z`: `z` is reached from `x` by `k` kid steps (any kid bits). -/
def Desc (x : Site) : ℕ → Site → Prop
  | 0, z => z = x
  | k + 1, z => ∃ y b, Desc x k y ∧ z = step y b

/-- **One-interval free-era lemma.**  Every depth-`k` descendant of `x` has `zc` in `2^k zc x + [0, 2^k)`. -/
theorem desc_interval {x : Site} : ∀ {k : ℕ} {z : Site}, Desc x k z → DescAt x k z := by
  intro k
  induction k with
  | zero =>
    intro z h
    refine ⟨0, by norm_num, ?_⟩
    simp only [Desc] at h
    subst h
    simp
  | succ k ih =>
    intro z h
    obtain ⟨y, b, hy, rfl⟩ := h
    obtain ⟨j, hj, e⟩ := ih hy
    refine ⟨2 * j + b.toNat, ?_, ?_⟩
    · have hb : b.toNat ≤ 1 := by cases b <;> simp
      rw [pow_succ]
      omega
    · rw [step_zc, e]
      push_cast
      ring

/-- For `k <= 10` no two depth-`k` descendants of one site differ by `1024`. -/
theorem desc_no_1024 {x z z' : Site} {k : ℕ} (hk : k ≤ 10) (h1 : Desc x k z) (h2 : Desc x k z')
    (h : zc z' = zc z + 1024) : False := by
  have hp : 2 ^ k ≤ 1024 := by
    calc 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hk
      _ = 1024 := by norm_num
  obtain ⟨j, hj, e1⟩ := desc_interval h1
  obtain ⟨j', hj', e2⟩ := desc_interval h2
  have key : ((((j' : ℤ) - j - 1024 : ℤ)) : ZMod 2049) = 0 := by
    push_cast
    linear_combination (-1) * e2 + e1 + h
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
  omega

/-- Kid-step form of `desc_disjoint_one`: depth-`k` descendants (`k <= 10`) of two sites at distance `1` are disjoint. -/
theorem desc_disjoint_one' {x x' z : Site} {k : ℕ} (hk : k ≤ 10) (hδ : zc x' = zc x + 1)
    (h1 : Desc x k z) (h2 : Desc x' k z) : False :=
  desc_disjoint_one hk hδ (desc_interval h1) (desc_interval h2)

/-- Kid-step form of `desc_disjoint_two` (`k <= 9`, distance `2`). -/
theorem desc_disjoint_two' {x x' z : Site} {k : ℕ} (hk : k ≤ 9) (hδ : zc x' = zc x + 2)
    (h1 : Desc x k z) (h2 : Desc x' k z) : False :=
  desc_disjoint_two hk hδ (desc_interval h1) (desc_interval h2)

#print axioms share_kid
#print axioms desc_disjoint_one
#print axioms desc_interval
#print axioms desc_no_1024
#print axioms desc_disjoint_one'
#print axioms desc_disjoint_two'
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
