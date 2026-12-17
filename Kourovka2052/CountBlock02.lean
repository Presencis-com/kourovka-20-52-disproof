module

public import Kourovka2052.SieveData

@[expose] public section

/-! Check smaller orders against the common table. -/

namespace Kourovka2052.Phase2

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem verifiedpage024 : page024.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage025 : page025.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage026 : page026.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage027 : page027.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage028 : page028.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage029 : page029.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage030 : page030.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage031 : page031.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage032 : page032.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage033 : page033.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage034 : page034.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage035 : page035.all (nodeOK database) = true := by decide +kernel


end Kourovka2052.Phase2
