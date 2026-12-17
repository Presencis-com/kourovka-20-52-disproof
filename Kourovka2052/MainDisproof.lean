module

public import Kourovka2052.HandExclusions
public import Kourovka2052.SieveExhaustion

@[expose] public section

/-! The counterexample parameter is `m = 16384` (`16 * m = 262144 = 2^18`). -/

namespace Kourovka2052

open Kourovka2052.Phase2

/-- Verbatim statement of Kourovka Notebook Problem 20.52 (D. MacHale), matching
`google-deepmind/formal-conjectures` (`FormalConjectures/Kourovka/20_52.lean`). -/
def Kourovka2052Statement : Prop :=
  ∀ m > 0, ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m

/-- **Independent zero-axiom disproof of Kourovka Notebook Problem 20.52 (D. MacHale).** -/
theorem kourovka_20_52_disproof : ¬ Kourovka2052Statement := by
  intro h
  obtain ⟨G, i, f, nc, ho, hgap⟩ := h 16384 (by decide)
  change Nat.card G = classes G + 262144 at hgap
  obtain ⟨j, hj, hn, hs⟩ := progression ho nc hgap
  change Nat.card G = orderAt j at hn
  have hr : realized (orderAt j) (orderAt j - 262144) :=
    ⟨G, i, f, hs, hn ▸ ho, hn, by omega⟩
  exact hand_exclusions hr (sieve_sound group_laws hj hr)

end Kourovka2052
