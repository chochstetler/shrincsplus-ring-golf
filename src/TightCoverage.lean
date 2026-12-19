import Raw
import Tight
namespace Short2755.Coverage
open Windows
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 100000

def tightTarget (w : Row) : Inputs :=
  match w.cap with
  | 1024 => limits 596765015965 2679037741 2725255584 100000000 7246950724 5514913898 -- G, 0.220000724
  | 611382492 => limits 599141877040 3119097298 2753338446 100000000 8443239496 6419195531 -- H, 0.254946946
  | 2056437386 => limits 604793871236 3351538967 2820777703 100000000 9087440007 6893510304 -- I, 0.270946453
  | 5333738689 => limits 617791355283 3887314137 2979401936 100000000 10579603139 7984866622 -- J, 0.306521182
  | 12148001999 => limits 645627892561 5054616482 3335838379 100000000 13863223545 10354052376 -- K, 0.378491919
  | 23265933138 => limits 693486251465 7386949829 4002582830 100000000 20514818480 15064476797 -- L, 0.508657994
  | 39128479546 => limits 767320594286 10684122048 5167522078 118000000 30198018334 21652494447 -- M, 0.653433217
  | 55336026449 => limits 850014022347 15411615838 6672925076 194000000 44336817400 31037378138 -- N, 0.836049995
  | 71761947897 => limits 941929510520 19409129779 8600523895 346000000 56829453291 38843832609 -- O, 0.933609605
  | _ => limits 0 0 0 0 0 0

theorem tightValid (w : Row) (hw : w ∈ tightTable) : Valid (tightTarget w) (budget w) := by
  simp only [tightTable, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold Valid <;> decide +kernel

theorem tightAll (w : Row) (hw : w ∈ tightTable)
    (r : Raw) (l : ℚ) (hf : Fits (r.norm l) (tightTarget w))
    (hp : ∀ d : ℚ, d = opt (r.norm l) (budget w) → 0 < d → acc*r.path (d/2^127)*2^127 ≤ acc*r.heavyM*2^127+l/(4*d)) :
    acc*r.muLo < c ∧ r.heavyM ≤ r.muLo ∧ ∃ D : ℚ, 0 < D ∧ 0 ≤ r.shift D ∧
      2*r.shift D+acc*r.heavyM ≤ 4*D ∧ r.Bs D+r.fire ≤ c+w.excess :=
  rawBound w _ (tightValid w hw) r l hf hp

#print axioms tightAll

/-- Alternative tolerances, scaling first moments linearly and second moments
quadratically with a common factor. No scaling law is assumed in the proof. -/
def jointTarget (w : Row) : Inputs :=
  match w.cap with
  | 1024 => limits 309557572639 6316737048 1413661124 100000000 8863542919 6745137078 -- G, 0.518726072
  | 611382492 => limits 334484262794 6830069489 1537112353 100000000 10321702133 7847346298 -- H, 0.558272215
  | 2056437386 => limits 349171996621 7141555700 1628549212 100000000 11179493719 8480491215 -- I, 0.577340501
  | 5333738689 => limits 381611284406 7833728714 1840384120 100000000 13169450319 9939532031 -- J, 0.617702532
  | 12148001999 => limits 446405850063 9233772926 2306495405 100000000 17510671477 13078228813 -- K, 0.691429003
  | 23265933138 => limits 553686917676 11594864611 3195705387 100000000 25709558451 18879087189 -- L, 0.798410807
  | 39128479546 => limits 683564645577 14566002184 4603467474 118000000 36676063236 26297363184 -- M, 0.890846213
  | 55336026449 => limits 818360578823 17747391795 6424433814 194000000 49155202322 34410422113 -- N, 0.962761269
  | 71761947897 => limits 931427849866 20557560102 8504635846 346000000 59520942363 40683508076 -- O, 0.988850906
  | _ => limits 0 0 0 0 0 0

theorem jointValid (w : Row) (hw : w ∈ tightTable) : Valid (jointTarget w) (budget w) := by
  simp only [tightTable, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold Valid <;> decide +kernel

#print axioms jointValid
end Short2755.Coverage
