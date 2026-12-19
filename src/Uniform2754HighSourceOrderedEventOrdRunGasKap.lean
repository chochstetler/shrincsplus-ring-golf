import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Field.Rat
import Uniform2754HighSourceOrderedEventOrdRunGas
import Uniform2754HighSourceOrderedEventOrdRunGas2
/-!
Run-gas rate certificate (CH48, rabatelr-1).  No `sorry`, no `native_decide`.  Additive, new names.

The table `kap s = kapN s / 1000000` for `s = 10..41` is Amine's third table (row (16,29,True), `Lam = 5`, real rates,
his 175315Z), forwarded by primary at 175605Z.  Every inequality below is checked by `norm_num` on exact rationals, one
date at a time.

What the table depends on: the rate bound `wbar = 14380/1000000`.  The real per-date rates `w s` enter only through the
hypotheses `0 <= w s` and `w s <= wbar`; nothing here derives them.  The table has 10% slack: the smallest ratio
`(kap s - 1)(kap s - kap (s+1)) / (wbar * Lam * kap (s+1))` is about `1.1000001`, at `s = 15`, so the rates can grow by a
factor of 1.1 before `kap_step` fails.  The largest step `kap s - kap (s+1)` is `0.28123`.  Tripwire run on this table:
`wbar = 15674/1000000` (factor 1.09) checks, and `wbar = 15962/1000000` (factor 1.11) fails `kap_step`.

Fallback tables, kept only for the record.  Don't switch back to them: their margin is far smaller and a small change in
the rate estimate breaks them.
* Amine's second table: minimum ratio 1.0010009, `kap 10 = 4584325/1000000`.  Its other values were not forwarded here.
* Amine's first table (174602Z, built as 93713b26e): minimum ratio about `1 + 4.9e-8` at `s = 23`.  Numerators by date:
  10 4581722; 11 4491557; 12 4400930; 13 4309815; 14 4218182; 15 4125999; 16 4033232; 17 3939841; 18 3845784; 19 3751012; 20 3655473; 21 3559106; 22 3461842; 23 3363605; 24 3264306; 25 3163842; 26 3062094; 27 2958923; 28 2854164; 29 2747618; 30 2639043; 31 2528140; 32 2414534; 33 2297741; 34 2177119; 35 2051792; 36 1920507; 37 1781365; 38 1631258; 39 1464457; 40 1268142; 41 1000000.

How it plugs in, for a date `s` in `10..40` and a rate `w` with `0 <= w <= wbar`:
* `Zrun_le` (OrdRunGas) with `u = w * Lam`, `kap = kap (s+1)`, `lam = kap s`.  `kap_zrun_hyps` gives its six
  hypotheses in order and `Zrun_le_kap` is the applied result.
* `Z3_le` (OrdRunGas2) for kid sites at date `s`: activities `a i` with `0 <= a i <= kap (s+1)` (an orphan site with
  `eta * kap (s+1)`, `eta <= 1`, or an unavailable site with `0` also qualifies), `u = w * Lam`, `f i = kap s`,
  `th i = 1 / (kap s - kap (s+1))`.  `kap_z3_hyps` gives its six hypotheses and `Z3_le_kap` is the applied result.
* `kap_le_Lam` gives `kap s <= Lam` for `s = 10..41`, from `kap 10 <= Lam` and monotonicity; `kap_41` is `kap 41 = 1`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
namespace RunGasKap

/-- Numerators of the certificate over the common denominator `1000000`.  Dates outside `10..41` are unused. -/
def kapN : ℕ → ℕ
  | 10 => 4839913
  | 11 => 4742237
  | 12 => 4644086
  | 13 => 4545433
  | 14 => 4446247
  | 15 => 4346496
  | 16 => 4246144
  | 17 => 4145150
  | 18 => 4043470
  | 19 => 3941054
  | 20 => 3837847
  | 21 => 3733787
  | 22 => 3628803
  | 23 => 3522815
  | 24 => 3415732
  | 25 => 3307447
  | 26 => 3197837
  | 27 => 3086758
  | 28 => 2974039
  | 29 => 2859473
  | 30 => 2742811
  | 31 => 2623743
  | 32 => 2501880
  | 33 => 2376720
  | 34 => 2247599
  | 35 => 2113609
  | 36 => 1973451
  | 37 => 1825161
  | 38 => 1665523
  | 39 => 1488617
  | 40 => 1281230
  | 41 => 1000000
  | _ => 0

/-- The certificate `kap_s`. -/
def kap (s : ℕ) : ℚ := (kapN s : ℚ) / 1000000

/-- The potential per run. -/
def Lam : ℚ := 5

/-- Upper bound on the real rates `w_s = pp^2 (1 + b)` (real range 0.01435243 to 0.01436655 over `s = 10..40`). -/
def wbar : ℚ := 14380 / 1000000

theorem kap_41 : kap 41 = 1 := by norm_num [kap, kapN]

theorem kap_10_le_Lam : kap 10 ≤ Lam := by norm_num [kap, kapN, Lam]

/-- The checked table: for every date `s = 10..40`, the growth-root inequality at the rate bound `wbar`, the step bound,
strict monotonicity and `1 <= kap s`. -/
theorem kap_step (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) :
    wbar * Lam * kap (s + 1) ≤ (kap s - 1) * (kap s - kap (s + 1)) ∧
      kap s - kap (s + 1) ≤ 1 ∧ kap (s + 1) < kap s ∧ 1 ≤ kap s := by
  interval_cases s <;> norm_num [kap, kapN, wbar, Lam]

theorem kap_le_Lam (s : ℕ) (h10 : 10 ≤ s) (h41 : s ≤ 41) : kap s ≤ Lam := by
  interval_cases s <;> norm_num [kap, kapN, Lam]

theorem kap_nonneg (s : ℕ) : 0 ≤ kap s := by unfold kap; positivity

/-- The hypotheses of `Zrun_le` with `u = w * Lam`, `kap = kap (s+1)`, `lam = kap s`, for any rate `0 <= w <= wbar`. -/
theorem kap_zrun_hyps (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) {w : ℚ} (hw0 : 0 ≤ w) (hw : w ≤ wbar) :
    0 ≤ w * Lam ∧ 0 ≤ kap (s + 1) ∧ kap (s + 1) < kap s ∧ kap s - kap (s + 1) ≤ 1 ∧ 1 ≤ kap s ∧
      w * Lam * kap (s + 1) ≤ (kap s - 1) * (kap s - kap (s + 1)) := by
  obtain ⟨hroot, hstep, hlt, h1⟩ := kap_step s h10 h40
  have hk := kap_nonneg (s + 1)
  have hL : (0 : ℚ) ≤ Lam := by norm_num [Lam]
  have hmono : w * Lam * kap (s + 1) ≤ wbar * Lam * kap (s + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hL) hk
  exact ⟨mul_nonneg hw0 hL, hk, hlt, hstep, h1, le_trans hmono hroot⟩

/-- `Zrun_le` at date `s`, with the certificate supplied. -/
theorem Zrun_le_kap (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) {w : ℚ} (hw0 : 0 ≤ w) (hw : w ≤ wbar)
    (l : List Bool) :
    Zrun (w * Lam) (kap (s + 1)) l false ≤ kap s ^ l.count true ∧
      (kap s - kap (s + 1)) * Zrun (w * Lam) (kap (s + 1)) l true ≤ kap s ^ l.count true := by
  obtain ⟨hu, hk, hkl, hl1, h1, hroot⟩ := kap_zrun_hyps s h10 h40 hw0 hw
  exact Zrun_le hu hk hkl hl1 h1 hroot l

/-- The hypotheses of `Z3_le` for date `s`: activities at most `kap (s+1)`, `u = w * Lam`, constant factors
`f = kap s` and `th = 1 / (kap s - kap (s+1))`. -/
theorem kap_z3_hyps (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) {w : ℚ} (hw0 : 0 ≤ w) (hw : w ≤ wbar)
    {a : ℕ → ℚ} (ha0 : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ≤ kap (s + 1)) :
    0 ≤ w * Lam ∧ (∀ i, 0 ≤ a i) ∧ (∀ _ : ℕ, 1 ≤ kap s) ∧
      (∀ _ : ℕ, 1 ≤ 1 / (kap s - kap (s + 1))) ∧
      (∀ i, 1 + a i * (1 / (kap s - kap (s + 1))) ≤ 1 / (kap s - kap (s + 1)) * kap s) ∧
      (∀ i, kap s + w * Lam * a i * a (i + 1) * (1 / (kap s - kap (s + 1))) ≤ kap s * kap s) := by
  obtain ⟨hu, hK, hKL, hd1, h1, hroot⟩ := kap_zrun_hyps s h10 h40 hw0 hw
  set K := kap (s + 1)
  set L := kap s
  set u := w * Lam
  have hd : 0 < L - K := by linarith
  set T := 1 / (L - K) with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hTd : T * (L - K) = 1 := by rw [hTdef]; field_simp
  have hT1 : 1 ≤ T := by nlinarith
  -- `u K T <= L - 1`, from `u K <= (L - 1)(L - K)`.
  have huKT : u * K * T ≤ L - 1 := by
    have := mul_le_mul_of_nonneg_right hroot hT0
    nlinarith
  refine ⟨hu, ha0, fun _ => h1, fun _ => hT1, ?_, ?_⟩
  · intro i
    have : a i * T ≤ K * T := mul_le_mul_of_nonneg_right (ha i) hT0
    nlinarith
  · intro i
    have hai := ha0 i
    have hai1 := ha0 (i + 1)
    -- `u a_i a_(i+1) T <= u K K T <= K (L - 1) <= L (L - 1)`.
    have e1 : a i * a (i + 1) ≤ K * K :=
      mul_le_mul (ha i) (ha (i + 1)) hai1 hK
    have e2 : u * (a i * a (i + 1)) * T ≤ u * (K * K) * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hu) hT0
    have e3 : u * (K * K) * T ≤ K * (L - 1) := by
      have := mul_le_mul_of_nonneg_left huKT hK
      nlinarith
    have e4 : K * (L - 1) ≤ L * (L - 1) :=
      mul_le_mul_of_nonneg_right hKL.le (by linarith)
    nlinarith

/-- `Z3_le` at date `s`, with the certificate supplied. -/
theorem Z3_le_kap (s : ℕ) (h10 : 10 ≤ s) (h40 : s ≤ 40) {w : ℚ} (hw0 : 0 ≤ w) (hw : w ≤ wbar)
    {a : ℕ → ℚ} (ha0 : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ≤ kap (s + 1)) (m i : ℕ) :
    let th : ℕ → ℚ := fun _ => 1 / (kap s - kap (s + 1))
    let f : ℕ → ℚ := fun _ => kap s
    0 ≤ (Z3 (w * Lam) a m i).1 ∧ 0 ≤ (Z3 (w * Lam) a m i).2.1 ∧ 0 ≤ (Z3 (w * Lam) a m i).2.2 ∧
      (Z3 (w * Lam) a m i).1 ≤ Pf f m i ∧
      (Z3 (w * Lam) a m i).2.1 * f i ≤ a i * th (i + 1) * Pf f m i ∧
      (Z3 (w * Lam) a m i).2.2 ≤ th i * Pf f m i := by
  intro th f
  obtain ⟨hu, ha', hf, hth, hO, hE⟩ := kap_z3_hyps s h10 h40 hw0 hw ha0 ha
  exact Z3_le (f := f) (th := th) hu ha' hf hth hO hE m i

#print axioms kap_step
#print axioms Zrun_le_kap
#print axioms Z3_le_kap
end RunGasKap
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
