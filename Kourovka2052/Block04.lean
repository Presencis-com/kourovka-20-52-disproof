module

public import Kourovka2052.Primes

@[expose] public section

/-! Orders in [184275, 219375). -/

namespace Kourovka2052

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked04 : block 184275 219375 = false := by decide +kernel

end Kourovka2052
