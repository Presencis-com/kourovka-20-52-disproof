module

public import Kourovka2052.SieveData

@[expose] public section

/-! Check smaller orders against the common table. -/

namespace Kourovka2052.Phase2

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem verifiedpage000 : page000.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage001 : page001.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage002 : page002.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage003 : page003.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage004 : page004.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage005 : page005.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage006 : page006.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage007 : page007.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage008 : page008.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage009 : page009.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage010 : page010.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage011 : page011.all (nodeOK database) = true := by decide +kernel


end Kourovka2052.Phase2
