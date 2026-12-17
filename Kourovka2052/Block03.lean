module

public import Kourovka2052.Primes

@[expose] public section

/-! Orders in [155925, 184275). -/

namespace Kourovka2052

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked03 : block 155925 184275 = false := by decide +kernel

end Kourovka2052
