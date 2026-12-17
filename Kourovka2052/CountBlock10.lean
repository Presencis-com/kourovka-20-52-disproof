module

public import Kourovka2052.SieveData

@[expose] public section

/-! Check smaller orders against the common table. -/

namespace Kourovka2052.Phase2

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem verifiedpage120 : page120.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage121 : page121.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage122 : page122.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage123 : page123.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage124 : page124.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage125 : page125.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage126 : page126.all (nodeOK database) = true := by decide +kernel


end Kourovka2052.Phase2
