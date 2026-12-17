module

public import Kourovka2052.SieveData

@[expose] public section

/-! Check smaller orders against the common table. -/

namespace Kourovka2052.Phase2

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem verifiedpage012 : page012.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage013 : page013.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage014 : page014.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage015 : page015.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage016 : page016.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage017 : page017.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage018 : page018.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage019 : page019.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage020 : page020.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage021 : page021.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage022 : page022.all (nodeOK database) = true := by decide +kernel

theorem verifiedpage023 : page023.all (nodeOK database) = true := by decide +kernel


end Kourovka2052.Phase2
