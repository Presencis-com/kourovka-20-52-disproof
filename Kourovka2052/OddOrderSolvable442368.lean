module

public import Kourovka2052.Reduction
public import Kourovka2052.Exhaustion

@[expose] public section

/-! Solvability of finite groups of odd order at most 442368. -/

theorem odd_order_solvable_le_442368
    {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) (hle : Nat.card G ≤ 442368) :
    Group.IsSolvable G :=
  Kourovka2052.reduce Kourovka2052.exhausted _ G rfl hodd hle
