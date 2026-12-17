module

public import Kourovka2052.Primes

@[expose] public section

/-! Orders in [259875, 307125). -/

namespace Kourovka2052

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked06 : block 259875 307125 = false := by decide +kernel

end Kourovka2052
