import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval3301 : markValue 1 1 3 1 1 3 base = (0x186707d0268cf5000000000000000000034a50b6bd634b3f0000000000000000000b3fd49cb1839f850000:Int) ∧
  markValue 1 1 3 1 1 4 base = (0x2068d660733335640000000000000000068e0ccc0d4bcfe78200000000000000002cd2532053486f95ec000000000000000057bc6fc44d9f00dc0700000:Int) ∧
  markValue 1 1 3 1 2 0 base = (0x0:Int) ∧
  markValue 1 1 3 1 2 1 base = (0x4b0f903bd2e3800:Int) ∧
  markValue 1 1 3 1 2 2 base = (0x958901572e213900000000000000000005a3cb64076047098000:Int) ∧
  markValue 1 1 3 1 2 3 base = (0xdf6d3480c26ca3aa800000000000000010da76c9ea0ab447638000000000000000348d2233704c1c64ca80000:Int) ∧
  markValue 1 1 3 1 3 0 base = (0x0:Int) ∧
  markValue 1 1 3 1 3 1 base = (0x185ee0408c73ff6c000:Int) := by decide +kernel
#print axioms meval3301
end Alias29.FastRows
