module

public import Kourovka2052.SieveTable
public import Kourovka2052.SieveBlock00
public import Kourovka2052.SieveBlock01
public import Kourovka2052.SieveBlock02
public import Kourovka2052.SieveBlock03
public import Kourovka2052.SieveBlock04
public import Kourovka2052.SieveBlock05
public import Kourovka2052.SieveBlock06
public import Kourovka2052.SieveBlock07
public import Kourovka2052.SieveBlock08
public import Kourovka2052.SieveBlock09
public import Kourovka2052.SieveBlock10
public import Kourovka2052.SieveBlock11
public import Kourovka2052.SieveBlock12
public import Kourovka2052.SieveBlock13
public import Kourovka2052.SieveBlock14
public import Kourovka2052.SieveBlock15
public import Kourovka2052.SieveBlock16
public import Kourovka2052.SieveBlock17
public import Kourovka2052.SieveBlock18
public import Kourovka2052.SieveBlock19
public import Kourovka2052.SieveBlock20
public import Kourovka2052.SieveBlock21
public import Kourovka2052.SieveBlock22
public import Kourovka2052.SieveBlock23

@[expose] public section

/-! Combine adjacent half-open intervals. -/

namespace Kourovka2052.Phase2

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem covered : Interval database targets 0 30037 :=
  (Interval.join (Interval.join (Interval.join (Interval.join covered00
  (Interval.join covered01
  covered02))
  (Interval.join covered03
  (Interval.join covered04
  covered05)))
  (Interval.join (Interval.join covered06
  (Interval.join covered07
  covered08))
  (Interval.join covered09
  (Interval.join covered10
  covered11))))
  (Interval.join (Interval.join (Interval.join covered12
  (Interval.join covered13
  covered14))
  (Interval.join covered15
  (Interval.join covered16
  covered17)))
  (Interval.join (Interval.join covered18
  (Interval.join covered19
  covered20))
  (Interval.join covered21
  (Interval.join covered22
  covered23)))))


theorem sieve_sound {R : Spectrum} {A : Trace} (laws : Laws R A)
    {i : ℕ} (hi : i < 30037) (hk : R (orderAt i) (orderAt i-262144)) :
    survives targets A (orderAt i) :=
  covered laws (counts_sound laws) i (Nat.zero_le _) hi hk

end Kourovka2052.Phase2
