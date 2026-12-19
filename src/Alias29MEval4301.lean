import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval4301 : markValue 2 0 3 1 1 3 base = (0x1a5b36b932fa57090d0000000000000002dea6b7f9c78ff4255500000000000000099da35e10ed94b64f450000:Int) ∧
  markValue 2 0 3 1 1 4 base = (0xc65bcfd9d0febc5d732c00000000000020658618e9c6df1a2d7192000000000000d91b2c87d63421a435c1e4000000000001a695793807900491b073ff00000:Int) ∧
  markValue 2 0 3 1 2 0 base = (0x0:Int) ∧
  markValue 2 0 3 1 2 1 base = (0x16d0b85adefc986c400:Int) ∧
  markValue 2 0 3 1 2 2 base = (0x101904131d94f90b60a800000000000000a83b212edee6b60f46ac000:Int) ∧
  markValue 2 0 3 1 2 3 base = (0x884bcdffd8f6d29bd4de6c00000000000b20c146e8b084c4ecadba9400000000002375e5f7e8a73942cec7cc2c0000:Int) ∧
  markValue 2 0 3 1 3 0 base = (0x0:Int) ∧
  markValue 2 0 3 1 3 1 base = (0x59fb7b136c68bd02992c000:Int) := by decide +kernel
#print axioms meval4301
end Alias29.FastRows
