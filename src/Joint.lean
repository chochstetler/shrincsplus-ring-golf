import TightCoverage
namespace Short2755.Joint
open Coverage Windows
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000
def d : ℚ := 692734 / 1000000
def D : ℚ := d / 2^127
def kap : Nat → Nat | 0 => 4568807940 | 1 => 2741284764 | _ => 1644770859
def oldKap : Nat → Nat | 0 => 7360392091 | 1 => 4416235255 | _ => 2649741153
def cost (k : Nat) : ℚ := acc * (slot k / (Zm : ℚ)) / ((16*2^k : Nat)*2^44)
theorem prices : ∀ k < 3, cost k ≤ kap k/2^8 * (4*D) ∧
    ((kap k - 1 : Nat) : ℚ)/2^8*(4*D) < cost k ∧
    (kap k : ℚ) ≤ (1644770859/2649741153)*oldKap k := by decide +kernel
-- Here l already includes the new kap. It is added directly to h.
def target (half : Bool) (w : Row) : Inputs :=
  match half,w.cap with
  | false, 1024 => limits 309557571445 6316737024 1413661119 100000000 8863542851 2434244973
  | false, 611382492 => limits 310790511249 6346250107 1428228432 100000000 8911184692 2445008911
  | false, 2056437386 => limits 313722347986 6416510042 1463210932 100000000 9024730407 2470623765
  | false, 5333738689 => limits 320464481806 6578505185 1545493458 100000000 9287205077 2529628992
  | false, 12148001999 => limits 334904019391 6927390550 1730386333 100000000 9855615802 2656460738
  | false, 23265933138 => limits 359729397822 7533162752 2076244061 100000000 10852204143 2875926842
  | false, 39128479546 => limits 398029196304 8481559397 2680528419 118000000 12435217535 3217780264
  | false, 55336026449 => limits 440924433257 9562115859 3461420200 194000000 14269488869 3604976470
  | false, 71761947897 => limits 488603393209 10783973900 4461315960 346000000 16378884387 4040233064
  | true, 1024 => limits 298382507983 6088702100 1362627792 100000000 8235144176 2261664286
  | true, 611382492 => limits 299570938520 6117149758 1376669223 100000000 8279408352 2271665093
  | true, 2056437386 => limits 302396935618 6184873301 1410388852 100000000 8384904016 2295463931
  | true, 5333738689 => limits 308895677642 6341020401 1489700968 100000000 8628770017 2350285863
  | true, 12148001999 => limits 322813946281 6677310965 1667919190 100000000 9156882121 2468125618
  | true, 23265933138 => limits 346743125733 7261214722 2001291415 100000000 10082815331 2672032231
  | true, 39128479546 => limits 383660297143 8175374140 2583761039 118000000 11553597808 2989649268
  | true, 55336026449 => limits 425007011174 9216922391 3336462538 194000000 13257824791 3349394421
  | true, 71761947897 => limits 470964755260 10394671218 4300261948 346000000 15217670477 3753792625
  | _,_ => limits 0 0 0 0 0 0
def allowance (half : Bool) (w : Row) := budget w - (if half then 72494/10^8 else 0)
def fixedCharge (x : Inputs) := (x.v + x.m^2/10^6 + shift x d ^ 2)/(4*d) + x.h + x.l + x.u + x.f
def OK (x : Inputs) (b : ℚ) : Prop :=
  0 ≤ x.h ∧ x.h ≤ x.m ∧ x.m < C ∧ 0 ≤ shift x d ∧ 2*shift x d+x.h ≤ 4*d ∧ fixedCharge x ≤ b
theorem checked (half : Bool) (w : Row) (hw : w ∈ tightTable) :
    OK (target half w) (allowance half w) := by
  simp only [tightTable, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases half <;> unfold OK <;> decide +kernel
#print axioms prices
#print axioms checked
end Short2755.Joint
