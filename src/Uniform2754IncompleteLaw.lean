import Uniform2754IncompleteBlockFold
import Uniform2754IncompleteSpec
/-!
The suffix blocks of the Incomplete line from the Lean-generated rank-word laws (judeallred-f1, CH40b).

The laws themselves (`Spec`, `comp`, `fee`, `spec28`, `spec32`, `comp_mass`) are in
`Uniform2754IncompleteSpec`, in this namespace.

* `suffixBlock`: the block of a cut, with the slot polynomials left as the remaining parameter.
-/
namespace Uniform2754.IncompleteLaw

open Finset

open IncompleteBlockFold in
/-- The suffix block of a law: only the slot polynomials remain as a parameter. -/
def suffixBlock (S : Spec) (cap : ℕ) (ret : ℚ≥0) (merge : Bool) (groups : List Group) : Block :=
  Block.ofWords (range S.count) S.comp S.fee cap ret merge groups

open IncompleteBlockFold in
/-- The two blocks of the incomplete interior charge: from cut 32 a later reuse costs `1/256` and
the two oldest windows merge; from cut 28 it costs `1/512`. -/
def block32 (cap : ℕ) (groups : List Group) : Block := suffixBlock spec32 cap (2⁻¹ ^ 8) true groups
open IncompleteBlockFold in
def block28 (cap : ℕ) (groups : List Group) : Block := suffixBlock spec28 cap (2⁻¹ ^ 9) false groups

end Uniform2754.IncompleteLaw
