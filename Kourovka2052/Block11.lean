module

public import Kourovka2052.Primes

@[expose] public section

/-! Orders in [429975, 442369). -/

namespace Kourovka2052

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked11 : block 429975 442369 = false := by decide +kernel

end Kourovka2052
