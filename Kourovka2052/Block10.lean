module

public import Kourovka2052.Primes

@[expose] public section

/-! Orders in [408375, 429975). -/

namespace Kourovka2052

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked10 : block 408375 429975 = false := by decide +kernel

end Kourovka2052
