module

public import Kourovka2052.Block00
public import Kourovka2052.Block01
public import Kourovka2052.Block02
public import Kourovka2052.Block03
public import Kourovka2052.Block04
public import Kourovka2052.Block05
public import Kourovka2052.Block06
public import Kourovka2052.Block07
public import Kourovka2052.Block08
public import Kourovka2052.Block09
public import Kourovka2052.Block10
public import Kourovka2052.Block11

@[expose] public section

/-! Contiguous block coverage. -/

namespace Kourovka2052

theorem exhausted (n : ℕ) (b : ℕ → ℕ) (M : Model n b) : False := by
  have := M.bound
  by_cases h0 : n < 59319
  · exact excludeBlock M checked00 (by omega) h0
  by_cases h1 : n < 118125
  · exact excludeBlock M checked01 (by omega) h1
  by_cases h2 : n < 155925
  · exact excludeBlock M checked02 (by omega) h2
  by_cases h3 : n < 184275
  · exact excludeBlock M checked03 (by omega) h3
  by_cases h4 : n < 219375
  · exact excludeBlock M checked04 (by omega) h4
  by_cases h5 : n < 259875
  · exact excludeBlock M checked05 (by omega) h5
  by_cases h6 : n < 307125
  · exact excludeBlock M checked06 (by omega) h6
  by_cases h7 : n < 354375
  · exact excludeBlock M checked07 (by omega) h7
  by_cases h8 : n < 363825
  · exact excludeBlock M checked08 (by omega) h8
  by_cases h9 : n < 408375
  · exact excludeBlock M checked09 (by omega) h9
  by_cases h10 : n < 429975
  · exact excludeBlock M checked10 (by omega) h10
  exact excludeBlock M checked11 (by omega) (by omega)

end Kourovka2052
