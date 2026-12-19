import Uniform2754IncompleteWord
import Mathlib.Algebra.BigOperators.Field
/-!
The rank-word laws of the Incomplete suffix blocks, generated in Lean (judeallred-f1, CH40b).

The suffix fold of `Uniform2754IncompleteBlockFold` takes the comparison law of a rank word as a
parameter.  For the Uniform12 middle words that law is a closed form: the words are the four-digit
tuples with digits at most `c` and digit sum `t`, in lexicographic order, and word `i` of `n` has
weight `(i+1) r / n - i r / n` (integer division), which spreads `r` as evenly as possible.  The
word from cut 28 has `(c, t, r) = (8, 12, 1445)` and the word from cut 32 has `(7, 12, 2025)`
(`UniformSum.json`, `decide.py` `specs`, `pack_join_round_rank.py`).  Nothing here is data.

* `uniformWt_sum`: the weights of a law sum to `r`.
* `comp_mass`: the comparison law of every word has total weight one, so by
  `IncompleteWord.live_mass` every centered label has a probability law (`live_comp_mass`).

This module holds the laws only, on narrow imports, for the kernel evaluators; the blocks built from
them (`suffixBlock`) are in `Uniform2754IncompleteLaw`.
-/
namespace Uniform2754.IncompleteLaw

open Finset

/-- A rank word: four digits. -/
abbrev Word := ℕ × ℕ × ℕ × ℕ

/-- All four-digit tuples with digits at most `c`, in lexicographic order. -/
def tuples (c : ℕ) : List Word :=
  (List.range (c + 1)).flatMap fun x0 => (List.range (c + 1)).flatMap fun x1 =>
    (List.range (c + 1)).flatMap fun x2 => (List.range (c + 1)).map fun x3 => (x0, x1, x2, x3)

/-- The words of a law: digit sum `t`. -/
def words (c t : ℕ) : List Word := (tuples c).filter fun x => x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = t

/-- The weight of word `i` of `n` when `r` is spread evenly. -/
def uniformWt (r n i : ℕ) : ℕ := (i + 1) * r / n - i * r / n

/-- **Closed form.**  The weights sum to `r`. -/
theorem uniformWt_sum (r n : ℕ) (h : 0 < n) : ∑ i ∈ range n, uniformWt r n i = r := by
  unfold uniformWt
  have mono : Monotone fun i : ℕ => i * r / n := fun a b hab =>
    Nat.div_le_div_right (Nat.mul_le_mul_right r hab)
  rw [Finset.sum_range_tsub mono]
  simp [Nat.mul_div_cancel_left r h]

/-- The failure mask of word `a` against an independent word `b`: bit `j` is set when digit `j` of
`a` is larger. -/
def cmpMask (a b : Word) : ℕ :=
  (if b.1 < a.1 then 1 else 0) + (if b.2.1 < a.2.1 then 2 else 0)
    + (if b.2.2.1 < a.2.2.1 then 4 else 0) + (if b.2.2.2 < a.2.2.2 then 8 else 0)

theorem cmpMask_lt (a b : Word) : cmpMask a b < 16 := by
  unfold cmpMask
  split_ifs <;> omega

/-- A law: digit cap, digit sum and total weight. -/
structure Spec where
  c : ℕ
  t : ℕ
  r : ℕ

namespace Spec
variable (S : Spec)

def count : ℕ := (words S.c S.t).length
def word (i : ℕ) : Word := (words S.c S.t).getD i (0, 0, 0, 0)

/-- The mass of word `i`. -/
def fee (i : ℕ) : ℚ≥0 := (uniformWt S.r S.count i : ℚ≥0) / S.r

/-- The comparison law of word `i`: the weight of each failure mask against an independent word. -/
def comp (i m : ℕ) : ℚ≥0 :=
  (∑ k ∈ range S.count, if cmpMask (S.word i) (S.word k) = m then (uniformWt S.r S.count k : ℚ≥0) else 0) / S.r

/-- **Closed form.**  The comparison law of every word has total weight one. -/
theorem comp_mass (hn : 0 < S.count) (hr : 0 < S.r) (i : ℕ) : ∑ m ∈ range 16, S.comp i m = 1 := by
  unfold comp
  rw [← sum_div, sum_comm]
  have pick : ∀ k ∈ range S.count, (∑ m ∈ range 16,
      if cmpMask (S.word i) (S.word k) = m then (uniformWt S.r S.count k : ℚ≥0) else 0)
      = uniformWt S.r S.count k := by
    intro k _
    rw [sum_ite_eq]
    simp [cmpMask_lt]
  rw [sum_congr rfl pick, ← Nat.cast_sum, uniformWt_sum S.r S.count hn]
  exact div_self (by exact_mod_cast hr.ne')

/-- The masses of the words sum to one. -/
theorem fee_mass (hn : 0 < S.count) (hr : 0 < S.r) : ∑ i ∈ range S.count, S.fee i = 1 := by
  unfold fee
  rw [← sum_div, ← Nat.cast_sum, uniformWt_sum S.r S.count hn]
  exact div_self (by exact_mod_cast hr.ne')

/-- Every centered label of every word has a probability law. -/
theorem live_comp_mass (hn : 0 < S.count) (hr : 0 < S.r) (i start : ℕ) (h : start ≤ 4) :
    IncompleteWord.mass (IncompleteWord.live (S.comp i) start) = 1 := by
  rw [IncompleteWord.live_mass _ _ h, S.comp_mass hn hr]

/-- A fresh activation of every word weighs `3/2`. -/
theorem fresh_comp_mass (hn : 0 < S.count) (hr : 0 < S.r) (i j : ℕ) (h : j < 4) :
    IncompleteWord.mass (IncompleteWord.fresh (S.comp i) j) = 2⁻¹ + 1 := by
  rw [IncompleteWord.fresh_mass _ _ h, S.comp_mass hn hr]

end Spec

/-- The word starting at cut 28 (digits at most 8) and the word starting at cut 32 (at most 7). -/
def spec28 : Spec := ⟨8, 12, 1445⟩
def spec32 : Spec := ⟨7, 12, 2025⟩

theorem count28 : spec28.count = 375 := by decide +kernel
theorem count32 : spec32.count = 315 := by decide +kernel

#print axioms uniformWt_sum
#print axioms Spec.comp_mass
#print axioms Spec.live_comp_mass
#print axioms Spec.fresh_comp_mass
#print axioms count28
#print axioms count32

end Uniform2754.IncompleteLaw
