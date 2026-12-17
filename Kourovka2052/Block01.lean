module

public import Kourovka2052.Primes

@[expose] public section

/-! Orders in [59319, 118125). -/

namespace Kourovka2052

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked01 : block 59319 118125 = false := by decide +kernel

end Kourovka2052
