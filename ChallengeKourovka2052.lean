module

public import Mathlib

@[expose] public section

/-!
# Challenge: Disproof of Kourovka Notebook Problem 20.52 (D. MacHale)

Verbatim negation of `Kourovka.«20.52».kourovka_20_52` from
`google-deepmind/formal-conjectures` (`FormalConjectures/Kourovka/20_52.lean`).
-/

namespace Kourovka2052

/-- Verbatim statement of Kourovka Notebook Problem 20.52 (D. MacHale). -/
def Kourovka2052Statement : Prop :=
  ∀ m > 0, ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m

/-- Disproof of Kourovka Notebook Problem 20.52 at `m = 16384` (`16 * m = 262144`). -/
theorem kourovka_20_52_disproof : ¬ Kourovka2052Statement := by
  sorry

end Kourovka2052
