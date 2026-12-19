import Mathlib.Algebra.Polynomial.Inductions
/-!
Kronecker evaluation of natural-number polynomials (judeallred-f1, CH40b).

The word tables of the Incomplete suffix are coefficients of products of polynomials
(`IncompleteWordZeta.tensor_closed`).  The kernel evaluates such a product as one natural number:
the polynomial at `x = 2^B`, by `Polynomial.eval_mul`.  This file proves the decode: when every
coefficient is below `x`, digit `i` in base `x` of the value is coefficient `i` (`kron_coeff`), and
the coefficients are all bounded by the value at `1` (`coeff_le_eval_one`), so the single check
`P.eval 1 < x` gives the whole decode (`kron_decode`).  For a product, `P.eval 1` is the product of
the values at `1`.
-/
namespace Uniform2754.IncompleteKronecker

open Polynomial

/-- **Decode.**  With every coefficient below `x`, digit `i` of `P(x)` in base `x` is the
coefficient of `X^i`. -/
theorem kron_coeff (x : ℕ) (P : ℕ[X]) (h : ∀ j, P.coeff j < x) (i : ℕ) :
    P.eval x / x ^ i % x = P.coeff i := by
  induction i generalizing P with
  | zero =>
    have e := congrArg (eval x) (X_mul_divX_add P)
    simp only [eval_add, eval_mul, eval_X, eval_C] at e
    rw [pow_zero, Nat.div_one, ← e, Nat.mul_add_mod, Nat.mod_eq_of_lt (h 0)]
  | succ i ih =>
    have e := congrArg (eval x) (X_mul_divX_add P)
    simp only [eval_add, eval_mul, eval_X, eval_C] at e
    have hx : 0 < x := lt_of_le_of_lt (Nat.zero_le _) (h 0)
    have hd : P.eval x / x = (divX P).eval x := by
      rw [← e, Nat.mul_add_div hx, Nat.div_eq_of_lt (h 0), add_zero]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hd, ih (divX P) (fun j => by rw [coeff_divX]; exact h _),
      coeff_divX]

/-- Every coefficient of a natural-number polynomial is at most its value at `1`. -/
theorem coeff_le_eval_one (P : ℕ[X]) (j : ℕ) : P.coeff j ≤ P.eval 1 := by
  rw [eval_eq_sum, sum_def]
  simp only [one_pow, mul_one]
  by_cases hj : j ∈ P.support
  · exact Finset.single_le_sum (f := fun e => P.coeff e) (fun _ _ => Nat.zero_le _) hj
  · rw [notMem_support_iff.mp hj]
    exact Nat.zero_le _

/-- **Decode from one check.**  If `P(1) < x`, every coefficient of `P` is digit `i` of `P(x)`. -/
theorem kron_decode (x : ℕ) (P : ℕ[X]) (h : P.eval 1 < x) (i : ℕ) :
    P.eval x / x ^ i % x = P.coeff i :=
  kron_coeff x P (fun j => lt_of_le_of_lt (coeff_le_eval_one P j) h) i

#print axioms kron_decode

end Uniform2754.IncompleteKronecker
