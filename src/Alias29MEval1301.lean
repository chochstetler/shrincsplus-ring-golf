import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval1301 : markValue 1 3 3 2 0 4 base = (0x1032c20533631e410000000000000000005b0cafcc71f8cb65800000000000000000c50f4874a961144f000000000000000000990f1ebbfa78c48d40000:Int) ∧
  markValue 1 3 3 3 0 1 base = (0x679bb52f3a6280:Int) ∧
  markValue 1 3 3 3 0 2 base = (0xce6832f416503b000000000000000000017daabd6fd69729800:Int) ∧
  markValue 1 3 3 3 0 3 base = (0x13466b021b356e027800000000000000004748738173441b703800000000000000004cb01e7d60412ade58000:Int) ∧
  markValue 1 3 3 4 0 1 base = (0x7d2ba3aae7f6a0700:Int) ∧
  markValue 1 3 3 4 0 2 base = (0xf95cf00e7a1d539f200000000000000001cae2cfd6b5463a0c9000:Int) ∧
  markValue 1 3 3 5 0 1 base = (0x86ecd34028d8cf9f6a00:Int) := by decide +kernel
#print axioms meval1301
end Alias29.FastRows
