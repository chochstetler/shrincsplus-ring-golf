import Uniform2754OrdinaryHistoryPermanent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def census : List (ℕ × ℕ × ℕ) :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,3,0),(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,2,0),(2,0,0),(2,0,1),(2,1,0),(3,0,0)]

def row (a c lag : ℕ) : List ℕ :=
  census.map fun p => top a c (calendarSlots lag p.1 p.2.1 p.2.2)

theorem fees010 : row 0 1 0 = [1,4,10,12,8,18,24,48,48,128,8,18,24,48,48,128,48,48,128,128] := by decide +kernel
theorem fees011 : row 0 1 1 = [1,3,6,6,8,16,16,48,48,128,8,16,16,48,48,128,48,48,128,128] := by decide +kernel
theorem fees012 : row 0 1 2 = [1,3,6,6,8,16,16,48,48,128,8,16,16,48,48,128,48,48,128,128] := by decide +kernel
theorem fees013 : row 0 1 3 = [1,3,6,6,5,10,10,14,14,16,8,16,16,28,28,32,48,48,64,128] := by decide +kernel
theorem fees100 : row 1 0 0 = [1,3,6,6,8,16,16,64,64,256,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees101 : row 1 0 1 = [1,3,6,6,8,16,16,64,64,256,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees102 : row 1 0 2 = [1,3,6,6,8,16,16,32,32,128,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees103 : row 1 0 3 = [1,3,6,6,4,8,8,12,12,16,8,16,16,32,32,64,64,64,128,256] := by decide +kernel
theorem fees110 : row 1 1 0 = [1,4,10,12,8,24,32,64,64,256,8,24,32,64,64,256,64,64,256,256] := by decide +kernel
theorem fees111 : row 1 1 1 = [1,3,6,6,8,16,16,64,64,256,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees112 : row 1 1 2 = [1,3,6,6,8,16,16,32,32,128,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees113 : row 1 1 3 = [1,3,6,6,6,12,12,16,16,32,8,16,16,32,32,64,64,64,128,256] := by decide +kernel

#print axioms fees113

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
