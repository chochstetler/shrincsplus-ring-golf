import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval4103 : markValue 2 0 1 2 1 0 base = (0x0:Int) ∧
  markValue 2 0 1 2 1 1 base = (0x0:Int) ∧
  markValue 2 0 1 2 1 2 base = (0x4637b2328663b2ab000000000000000002ba78bff1b6a628fd40000:Int) ∧
  markValue 2 0 1 2 1 3 base = (0x62aab5666b66a260cb360000000000000512a13fda1b9a57d0f8560000000000000bbfdbb668318d2fd7155f00000:Int) ∧
  markValue 2 0 1 2 2 0 base = (0x15ea496a497f2e0000000000000000000033032b921d727c000:Int) ∧
  markValue 2 0 1 2 2 1 base = (0xd350ae6a29343cd30000000000000000085dfcfc61181d8034000000000000000013bf40c9ae1e2a49e20000:Int) ∧
  markValue 2 0 1 2 2 2 base = (0x7b506bd15098947e42b8000000000000082eb4a7d704b62ff68ed000000000000038793a14fbca063d24f630000000000000d54468ab45cebcbf4ee7600000:Int) ∧
  markValue 2 0 1 2 3 0 base = (0x57dde2180b95600ec0000000000000000a01081ded315ddd750000000000000000143979bf0b9c405c350000:Int) := by decide +kernel
#print axioms meval4103
end Alias29.FastRows
