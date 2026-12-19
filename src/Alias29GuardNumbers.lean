import Alias29Five
namespace Short2755.Primary.RootGame.Alias29.Saturate
open Finset
set_option maxHeartbeats 1500000
def denom : ℕ := 1020^4*6120^3
def cellNum (k r : ℕ) (sq : Bool) : ℕ :=
  if k ≥ 4 then denom else
  match k,r with
  | 0,0 => 0
  | 0,1 => 0
  | 0,2 => 241045414878320640000
  | 0,3 => 4467332098042123392000
  | 1,0 => if sq then 1318662154598400000 else 553276972099584000000
  | 1,1 => if sq then 550516916640163968000 else 5507483984505838080000
  | 1,2 => 14855961840633958464000
  | 1,3 => 26989751848766845636800
  | 2,0 => if sq then 2127416882898806784000 else 18409980753113425920000
  | 2,1 => 31014143841011713920000
  | 2,2 => 44361040345197005001600
  | 2,3 => 57625375378621784282640
  | 3,0 => 49371769846965597696000
  | 3,1 => 61650291105948972153600
  | 3,2 => 73580554149550865958240
  | 3,3 => 84847606515483360614420
  | _,_ => denom
def plain (k r : ℕ) : ℚ :=
  match k,r with
  | 0,0 => 0/1020
  | 0,1 => 0/6242400
  | 0,2 => 37114784/38203488000
  | 0,3 => 4209666811824/233805346560000
  | 1,0 => 2320/1040400
  | 1,1 => 141335108/6367248000
  | 1,2 => 2333184107268/38967557760000
  | 1,3 => 25941706890394892/238481453491200000
  | 2,0 => 78740632/1061208000
  | 2,1 => 811814456340/6494592960000
  | 2,2 => 7106407847173684/39746908915200000
  | 2,3 => 56495466057472337532/243251082561024000000
  | 3,0 => 215389451032/1082432160000
  | 3,1 => 1646009310146444/6624484819200000
  | 3,2 => 12022966364305697052/40541847093504000000
  | 3,3 => 84847606515483360614420/248116104212244480000000
  | _,_ => 1
def discount (k r : ℕ) : ℚ :=
  if k=1 ∧ r=0 then (2320*1020-5640)/1020^3
  else if k=2 ∧ r=0 then 71034368512/1020^4
  else if k=1 ∧ r=1 then 129751688324/(6*1020^4)
  else 0

def simple (k r : ℕ) (sq : Bool) :=
  let m := if k < 4 ∧ r < 4 then plain k r else 1
  if sq then m - discount k r else m
theorem small : ∀ k < 4, ∀ r < 5, ∀ sq : Bool, simple k r sq = (cellNum k r sq : ℚ) / denom := by
  decide +kernel
theorem reduced (k r : ℕ) (sq : Bool) (hr : r ≤ 4) :
    simple k r sq = (cellNum k r sq : ℚ) / denom := by
  by_cases h : k < 4
  · exact small k h r (by omega) sq
  · have u : cellNum k r sq = denom := if_pos (Nat.le_of_not_gt h)
    have e : simple k r sq = 1 := by
      have g : ¬(k < 4 ∧ r < 4) := by omega
      have a : ¬(k=1 ∧ r=0) := by omega
      have b : ¬(k=2 ∧ r=0) := by omega
      have c : ¬(k=1 ∧ r=1) := by omega
      simp only [simple,discount,if_neg g,if_neg a,if_neg b,if_neg c,sub_zero,ite_self]
    exact e.trans ((by decide +kernel : (1:ℚ) = (denom:ℚ)/denom).trans
      (congrArg (fun i : ℕ => (i:ℚ)/denom) u.symm))

def amount (k l z h : ℕ) (sq : Bool) := eval (fun i => cellNum k i sq) l z h
end Short2755.Primary.RootGame.Alias29.Saturate
