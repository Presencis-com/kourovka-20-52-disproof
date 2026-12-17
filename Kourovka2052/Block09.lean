module

public import Kourovka2052.Primes

@[expose] public section

/-! Orders in [363825, 408375). -/

namespace Kourovka2052

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked09 : block 363825 408375 = false := by decide +kernel

end Kourovka2052
