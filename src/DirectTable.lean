import Prepay
namespace Short2755.Primary.Continuation
open Windows Credit Pooled Exit
set_option exponentiation.threshold 100000
set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

-- Raw external counts at scale 2^184. Slot 30 has zero weight below 15.
def counts : List (ℕ × ℕ × ℕ) := [
  (10, 880858825478581315018, 0),
  (11, 1694682071741016115673, 0),
  (12, 3142964997605867898113, 0),
  (13, 5647719672488009592544, 0),
  (14, 9872775648522807171355, 0),
  (15, 16844179216146880980371, 3004817950653985973781),
  (16, 28123095696649087343284, 4940985691613877814402),
  (17, 46051362735411241706655, 7975821290913345766396),
  (18, 74096807451346156321900, 12661108082231403751879),
  (19, 117334255308971288561795, 19795037663575945501967),
  (20, 183110200217916479125919, 30520475212928999448040),
  (21, 281953239205775455954319, 46458331071946430469879),
  (22, 428813224361928734566015, 69887371762632389963324),
  (23, 644734616103571064468021, 103985062216962732049548),
  (24, 959103431760904397544964, 153148245081334465641135),
  (25, 1412644994187753360675629, 223418032157361071232410),
  (26, 2061401905805338590701060, 323040142169978817341848),
  (27, 2981983586963247145700610, 463201947280075643662736)]
def relative (k q v : ℕ) : ℚ :=
  (v : ℚ) * 2^16 / Second.at2 Second.Mt k q

def total (w : Row) : ℚ :=
  ((splitWeights w).zipWith (fun v r =>
    v.1 * relative 0 r.1 r.2.1 + v.2 * relative 1 r.1 r.2.2) counts).sum / 10^12
def fraction : ℚ := 50270/10000

theorem fitsEqual : fraction < 6 := by decide +kernel

theorem capTable (w : Row) (hw : w ∈ tightTable) :
    (splitWeights w).length = counts.length ∧
    ((splitWeights w).take 5).all (fun v => v.2 == 0) = true ∧
    total w ≤ fraction * selectM w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem remaining {w : Row} (hw : w ∈ tightTable) {xs : List Slice}
    (direct : (xs.map paid).sum ≤ total w)
    (rest : E (xs.map other) id ≤ (6-fraction)*selectM w) :
    E (xs.map whole) id ≤ 6*selectM w := by
  rw [(addCost xs).1]
  linarith only [direct, rest, (capTable w hw).2.2]

-- Consume the actual window price, preserving room for any omitted classes.
def equalMean {w : Row} (hw : w ∈ tightTable) {price extra : ℚ}
    (bound : price ≤ (part false w).m + total w + extra)
    (nonneg : 0 ≤ total w + extra)
    (room : extra ≤ (6-fraction)*selectM w) :
    Credit.Cover price (part false w).m (part true w).m (one .equal) := by
  refine ⟨[], total w + extra, nonneg, ?_, ?_⟩
  · simp only [List.map_nil,List.sum_nil,add_zero]
    linarith only [bound]
  · simp only [List.map_nil,List.sum_nil,zero_add,one]
    have hc := (capTable w hw).2.2
    unfold selectM at hc room
    linarith only [hc,room]

#print axioms equalMean
#print axioms capTable
#print axioms remaining
end Short2755.Primary.Continuation
