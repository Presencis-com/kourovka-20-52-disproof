module

public import Kourovka2052.Primes

@[expose] public section

/-! Orders in [118125, 155925). -/

namespace Kourovka2052

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked02 : block 118125 155925 = false := by decide +kernel

end Kourovka2052
