module

public import Kourovka2052.Primes

@[expose] public section

/-! Orders in [354375, 363825). -/

namespace Kourovka2052

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked08 : block 354375 363825 = false := by decide +kernel

end Kourovka2052
