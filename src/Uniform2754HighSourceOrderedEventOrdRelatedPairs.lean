import Uniform2754HighSourceOrderedEventOrdFreeChain
/-!
Related pairs have six possible offsets (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

Two paired sites `y`, `sh y` and `y'`, `sh y'` are RELATED when some site `u` of the first and `u'` of the second are `AntiOff`, in either direction (offsets 512, 1537, 1536).
`related_pairs_six` : then `zc y' - zc y` is one of `+-511, +-512, +-513`, so a pair is related to at most six pairs (`related_pairs_card` : the residues `zc y'` of the candidates lie in a finset of at most 6 residues).
(The offsets 1536 = -513 and 1537 = -512 together with the shift `1024` of `sh` collapse `{+-512, +-513} + {0, +-1024}` to `{+-511, +-512, +-513}`: 6, not 12.)
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem six_core (a a' e e' δ : ZMod 2049) (he : e = 0 ∨ e = 1024) (he' : e' = 0 ∨ e' = 1024)
    (hδ : δ = 512 ∨ δ = 1537 ∨ δ = 1536) (hh : a' + e' = a + e + δ ∨ a + e = a' + e' + δ) :
    a' = a + 511 ∨ a' = a + 512 ∨ a' = a + 513 ∨ a' = a + (-511) ∨ a' = a + (-512) ∨ a' = a + (-513) := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> rcases hδ with rfl | rfl | rfl <;> rcases hh with h | h
  · right; left
    linear_combination h + (0) * h0
  · right; right; right; right; left
    linear_combination (-1) * h + (0) * h0
  · right; right; right; right; left
    linear_combination h + (1) * h0
  · right; left
    linear_combination (-1) * h + (-1) * h0
  · right; right; right; right; right
    linear_combination h + (1) * h0
  · right; right; left
    linear_combination (-1) * h + (-1) * h0
  · right; right; right; right; left
    linear_combination h + (0) * h0
  · right; right; left
    linear_combination (-1) * h + (-1) * h0
  · right; right; left
    linear_combination h + (0) * h0
  · right; right; right; right; left
    linear_combination (-1) * h + (-1) * h0
  · right; left
    linear_combination h + (0) * h0
  · right; right; right; left
    linear_combination (-1) * h + (-1) * h0
  · right; right; right; right; right
    linear_combination h + (1) * h0
  · right; left
    linear_combination (-1) * h + (0) * h0
  · right; left
    linear_combination h + (1) * h0
  · right; right; right; right; right
    linear_combination (-1) * h + (0) * h0
  · left
    linear_combination h + (1) * h0
  · right; right; right; right; left
    linear_combination (-1) * h + (0) * h0
  · right; left
    linear_combination h + (0) * h0
  · right; right; right; right; left
    linear_combination (-1) * h + (0) * h0
  · right; right; right; right; left
    linear_combination h + (1) * h0
  · right; left
    linear_combination (-1) * h + (-1) * h0
  · right; right; right; right; right
    linear_combination h + (1) * h0
  · right; right; left
    linear_combination (-1) * h + (-1) * h0

theorem related_pairs_six {y y' u u' : Site} (hu : u = y ∨ u = sh y) (hu' : u' = y' ∨ u' = sh y')
    (h : AntiOff u u' ∨ AntiOff u' u) :
    zc y' = zc y + 511 ∨ zc y' = zc y + 512 ∨ zc y' = zc y + 513 ∨
      zc y' = zc y + (-511) ∨ zc y' = zc y + (-512) ∨ zc y' = zc y + (-513) := by
  obtain ⟨e, he, hue⟩ : ∃ e : ZMod 2049, (e = 0 ∨ e = 1024) ∧ zc u = zc y + e := by
    rcases hu with rfl | rfl
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨1024, Or.inr rfl, sh_zc y⟩
  obtain ⟨e', he', hue'⟩ : ∃ e' : ZMod 2049, (e' = 0 ∨ e' = 1024) ∧ zc u' = zc y' + e' := by
    rcases hu' with rfl | rfl
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨1024, Or.inr rfl, sh_zc y'⟩
  rcases h with h | h
  · rcases antiOff_zc h with hz | hz | hz
    · exact six_core (zc y) (zc y') e e' 512 he he' (Or.inl rfl) (Or.inl (by rw [← hue, ← hue', hz]))
    · exact six_core (zc y) (zc y') e e' 1537 he he' (Or.inr (Or.inl rfl)) (Or.inl (by rw [← hue, ← hue', hz]))
    · exact six_core (zc y) (zc y') e e' 1536 he he' (Or.inr (Or.inr rfl)) (Or.inl (by rw [← hue, ← hue', hz]))
  · rcases antiOff_zc h with hz | hz | hz
    · exact six_core (zc y) (zc y') e e' 512 he he' (Or.inl rfl) (Or.inr (by rw [← hue, ← hue', hz]))
    · exact six_core (zc y) (zc y') e e' 1537 he he' (Or.inr (Or.inl rfl)) (Or.inr (by rw [← hue, ← hue', hz]))
    · exact six_core (zc y) (zc y') e e' 1536 he he' (Or.inr (Or.inr rfl)) (Or.inr (by rw [← hue, ← hue', hz]))

theorem related_pairs_card (y : Site) :
    ∃ T : Finset (ZMod 2049), T.card ≤ 6 ∧ ∀ y' u u' : Site, (u = y ∨ u = sh y) → (u' = y' ∨ u' = sh y') →
      (AntiOff u u' ∨ AntiOff u' u) → zc y' ∈ T := by
  refine ⟨{zc y + 511, zc y + 512, zc y + 513, zc y + (-511), zc y + (-512), zc y + (-513)}, Finset.card_le_six, ?_⟩
  intro y' u u' hu hu' h
  have := related_pairs_six hu hu' h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact this

/-- The six offsets split into the three bond types: `+-512` (kid chain of 6 sites), `+-513` (4 sites), `+-511` (2 sites). -/
theorem related_pairs_split {y y' u u' : Site} (hu : u = y ∨ u = sh y) (hu' : u' = y' ∨ u' = sh y')
    (h : AntiOff u u' ∨ AntiOff u' u) :
    (zc y' = zc y + 512 ∨ zc y' = zc y + (-512)) ∨ (zc y' = zc y + 513 ∨ zc y' = zc y + (-513)) ∨
      (zc y' = zc y + 511 ∨ zc y' = zc y + (-511)) := by
  rcases related_pairs_six hu hu' h with h1 | h1 | h1 | h1 | h1 | h1
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inl (Or.inl h1)
  · exact Or.inr (Or.inl (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h1))
  · exact Or.inl (Or.inr h1)
  · exact Or.inr (Or.inl (Or.inr h1))

/-- At the exact offset `512` the kids of the second pair are the antipodes of the kids of the first: the 6 kid sites of the bond are one `sh`-chain. -/
theorem step_off512 {y y' : Site} (h : zc y' = zc y + 512) (b : Bool) :
    step y' b = sh (step y b) ∧ step (sh y') b = sh (step (sh y) b) := by
  constructor
  · apply zc_inj
    simp only [step_zc, sh_zc, h]
    ring
  · apply zc_inj
    simp only [step_zc, sh_zc, h]
    ring

theorem kids_pair_off512 {y y' : Site} (h : zc y' = zc y + 512) :
    kids ({y', sh y'} : Finset Site) = (kids ({y, sh y} : Finset Site)).image sh := by
  ext z
  simp only [mem_kids, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx | hx, b, rfl⟩
    · subst hx
      exact ⟨step y b, ⟨y, Or.inl rfl, b, rfl⟩, ((step_off512 h b).1).symm⟩
    · subst hx
      exact ⟨step (sh y) b, ⟨sh y, Or.inr rfl, b, rfl⟩, ((step_off512 h b).2).symm⟩
  · rintro ⟨k, ⟨x, hx | hx, b, rfl⟩, rfl⟩
    · subst hx
      exact ⟨y', Or.inl rfl, b, (step_off512 h b).1⟩
    · subst hx
      exact ⟨sh y', Or.inr rfl, b, (step_off512 h b).2⟩

/-- The kids of the pair `{y, sh y}` are the three sites `2 y - 1, 2 y, 2 y + 1`: `zc z = 2 zc y + e`, `e ∈ {-1, 0, 1}`. -/
theorem pair_kid_cases {y z : Site} (hz : z ∈ kids ({y, sh y} : Finset Site)) :
    ∃ e : ℤ, -1 ≤ e ∧ e ≤ 1 ∧ zc z = 2 * zc y + (e : ZMod 2049) := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  obtain ⟨x, hx, b, rfl⟩ := (mem_kids _ _).1 hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · cases b
    · exact ⟨0, by norm_num, by norm_num, by rw [step_zc]; simp⟩
    · exact ⟨1, by norm_num, by norm_num, by rw [step_zc]; simp⟩
  · cases b
    · refine ⟨-1, by norm_num, by norm_num, ?_⟩
      rw [step_zc, sh_zc]
      simp only [Bool.toNat_false, Nat.cast_zero, Int.cast_neg, Int.cast_one]
      linear_combination 2 * 0 + 1 * h0
    · refine ⟨0, by norm_num, by norm_num, ?_⟩
      rw [step_zc, sh_zc]
      simp only [Bool.toNat_true, Nat.cast_one, Int.cast_zero]
      linear_combination 1 * h0

/-- An antipodal link between a kid `k = 2 y + e` of the first pair and a kid `k' = 2 y' + e'` of the second (`y' = y + c`): `sh k = k'` iff `e - e' = 2 c - 1024` modulo 2049. -/
theorem link_AB_iff {k k' : Site} {y y' : Site} {c : ZMod 2049} {e e' : ℤ} (hc : zc y' = zc y + c)
    (hk : zc k = 2 * zc y + (e : ZMod 2049)) (hk' : zc k' = 2 * zc y' + (e' : ZMod 2049)) :
    sh k = k' ↔ (((e - e' : ℤ)) : ZMod 2049) = 2 * c - 1024 := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  constructor
  · intro h
    have h1 := congrArg zc h
    rw [sh_zc, hk, hk', hc] at h1
    push_cast
    linear_combination h1
  · intro h
    apply zc_inj
    rw [sh_zc, hk, hk', hc]
    push_cast at h
    linear_combination h

/-- The same for the other direction: `sh k' = k` iff `e - e' = 2 c + 1024` modulo 2049. -/
theorem link_BA_iff {k k' : Site} {y y' : Site} {c : ZMod 2049} {e e' : ℤ} (hc : zc y' = zc y + c)
    (hk : zc k = 2 * zc y + (e : ZMod 2049)) (hk' : zc k' = 2 * zc y' + (e' : ZMod 2049)) :
    sh k' = k ↔ (((e - e' : ℤ)) : ZMod 2049) = 2 * c + 1024 := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  constructor
  · intro h
    have h1 := congrArg zc h
    rw [sh_zc, hk, hk', hc] at h1
    push_cast
    linear_combination (-1) * h1
  · intro h
    apply zc_inj
    rw [sh_zc, hk, hk', hc]
    push_cast at h
    linear_combination (-1) * h

/-- The numbers of solutions `(e, e')` in `{-1, 0, 1}^2` of the two link equations: the antipodal links of the bonds. -/
theorem link_counts :
    (((Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).filter (fun p => (p.1 - p.2 - (2 * 512 - 1024)) % 2049 = 0)).card = 3) ∧
    (((Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).filter (fun p => (p.1 - p.2 - (2 * 512 + 1024)) % 2049 = 0)).card = 2) ∧
    (((Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).filter (fun p => (p.1 - p.2 - (2 * 513 - 1024)) % 2049 = 0)).card = 1) ∧
    (((Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).filter (fun p => (p.1 - p.2 - (2 * 513 + 1024)) % 2049 = 0)).card = 2) ∧
    (((Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).filter (fun p => (p.1 - p.2 - (2 * 511 - 1024)) % 2049 = 0)).card = 1) ∧
    (((Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).filter (fun p => (p.1 - p.2 - (2 * 511 + 1024)) % 2049 = 0)).card = 0) := by
  decide

theorem pair_kids_eq (y : Site) :
    kids ({y, sh y} : Finset Site) = {step y false, step y true, step (sh y) false} := by
  have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
  have hsame : step (sh y) true = step y false := by
    apply zc_inj
    rw [step_zc, step_zc, sh_zc]
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
    linear_combination 1 * h0
  ext z
  simp only [mem_kids, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx | hx, b, rfl⟩
    · subst hx
      cases b
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · subst hx
      cases b
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl hsame
  · rintro (rfl | rfl | rfl)
    · exact ⟨y, Or.inl rfl, false, rfl⟩
    · exact ⟨y, Or.inl rfl, true, rfl⟩
    · exact ⟨sh y, Or.inr rfl, false, rfl⟩

theorem pair_kids_card (y : Site) : (kids ({y, sh y} : Finset Site)).card = 3 := by
  rw [pair_kids_eq]
  refine Finset.card_eq_three.2 ⟨step y false, step y true, step (sh y) false, ?_, ?_, ?_, rfl⟩
  · intro h
    have h1 := congrArg zc h
    rw [step_zc, step_zc] at h1
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero] at h1
    have : (1 : ZMod 2049) = 0 := by linear_combination (-1) * h1
    exact absurd this (by decide)
  · intro h
    have h1 := congrArg zc h
    rw [step_zc, step_zc, sh_zc] at h1
    simp only [Bool.toNat_false, Nat.cast_zero] at h1
    have : (2048 : ZMod 2049) = 0 := by linear_combination (-1) * h1
    exact absurd this (by decide)
  · intro h
    have h1 := congrArg zc h
    rw [step_zc, step_zc, sh_zc] at h1
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero] at h1
    have : (2047 : ZMod 2049) = 0 := by linear_combination (-1) * h1
    exact absurd this (by decide)

theorem pair_kids_disjoint {y y' : Site} {c0 : ℤ} (hc : zc y' = zc y + (c0 : ZMod 2049))
    (hr : (511 ≤ c0 ∧ c0 ≤ 513) ∨ (-513 ≤ c0 ∧ c0 ≤ -511)) :
    Disjoint (kids ({y, sh y} : Finset Site)) (kids ({y', sh y'} : Finset Site)) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨e, he1, he2, hze⟩ := pair_kid_cases hz
  obtain ⟨e', he1', he2', hze'⟩ := pair_kid_cases hz'
  have key : ((((e - e' - 2 * c0 : ℤ))) : ZMod 2049) = 0 := by
    push_cast
    rw [hc] at hze'
    linear_combination hze' - hze
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> interval_cases e <;> interval_cases e' <;> interval_cases c0 <;> omega

theorem pair_kids_union_card {y y' : Site} {c0 : ℤ} (hc : zc y' = zc y + (c0 : ZMod 2049))
    (hr : (511 ≤ c0 ∧ c0 ≤ 513) ∨ (-513 ≤ c0 ∧ c0 ≤ -511)) :
    (kids ({y, sh y} : Finset Site) ∪ kids ({y', sh y'} : Finset Site)).card = 6 := by
  rw [Finset.card_union_of_disjoint (pair_kids_disjoint hc hr), pair_kids_card, pair_kids_card]

#print axioms related_pairs_six
#print axioms related_pairs_card
#print axioms related_pairs_split
#print axioms step_off512
#print axioms pair_kid_cases
#print axioms link_AB_iff
#print axioms link_BA_iff
#print axioms link_counts
#print axioms pair_kids_eq
#print axioms pair_kids_card
#print axioms pair_kids_disjoint
#print axioms pair_kids_union_card
#print axioms kids_pair_off512
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
