import DirectTable
namespace Short2755.Primary.RepairHist
open Credit Windows Pooled Exit Continuation
set_option maxHeartbeats 90000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
-- External isolated round 12 charges, retaining masks at c=0. Units 2^-184.
def terminal : List (ℕ × ℕ × ℕ) := [
  (10, 6696977594884016568, 0),
  (11, 17889274622211407433, 0),
  (12, 44858247282028065515, 0),
  (13, 106569850628503434186, 0),
  (14, 241569263418879073137, 0),
  (15, 525461737064139487087, 86591542333164002645),
  (16, 1101878385759694788967, 178530777455789070251),
  (17, 2236389039438643951542, 356649052602968282847),
  (18, 4407559015956596147521, 692525872291529511042),
  (19, 8458694310455982530155, 1310564870509070060914),
  (20, 15844702356913227835815, 2422759998979508823231),
  (21, 29027558659448760100579, 4383462551782977664555),
  (22, 52104731604247666633754, 7775559514396920218723),
  (23, 91774866490807203392340, 13542861943133161043376),
  (24, 158831825474279538670532, 23189692595812345051237),
  (25, 270431790512758352417393, 39083627974642349608442),
  (26, 453456339228945024996495, 64901630958124397161330),
  (27, 749551261919713659920448, 106289330054200618003631)]
def factor : ℚ := 302259/1000000

def endCost (w : Row) : ℚ :=
  ((splitWeights w).zipWith (fun v r =>
    v.1 * relative 0 r.1 r.2.1 + v.2 * relative 1 r.1 r.2.2) terminal).sum / 10^12
theorem terminalOrdered : terminal.map Prod.fst = Continuation.counts.map Prod.fst := by decide +kernel
theorem bounded (w : Row) (hw : w ∈ tightTable) : endCost w ≤ factor * Pooled.selectM w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms bounded
end Short2755.Primary.RepairHist
