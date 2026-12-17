module

public import Kourovka2052.Centralizers

@[expose] public section

/-! Assemble the numerical model and reduce solvability to its exclusion by strong
induction, keeping the universe fixed for subgroups and quotients. -/

namespace Kourovka2052
open Subgroup

theorem minimalModel {G : Type*} [Group G] [Finite G] [Minimal G]
    (hle : Nat.card G ≤ 442368) : Model (Nat.card G) (counts G) where
  nontrivial := Finite.one_lt_card
  odd := Minimal.odd
  bound := hle
  choices := by
    intro x hx
    have : Fact x.p.Prime := ⟨hx.1⟩
    let P : Sylow x.p G := default
    refine ⟨many hx, count_dvd G x.p, mod_count G x.p, smallChoice hx, ?_⟩
    rw [← normSize P]
    exact validLocal (normProper P.isPGroup (P.ne_bot_of_dvd_card hx.2.1))
  fusionPairs := by
    intro x hx
    have : Fact x.p.Prime := ⟨hx.1⟩
    refine ⟨_, intersectionPairs hx, ?_⟩
    intro ho
    let P : Sylow x.p G := default
    refine ⟨outerNeeded hx P (Or.inr ho) (autoWeight (p := x.p) (a := x.a) (sylowSize hx P)), ?_⟩
    intro hn
    obtain ⟨Q,hQ⟩ := not_forall.mp hn
    obtain ⟨z,hz,hz',hw⟩ := autoRefined (p := x.p) (a := x.a) (sylowSize hx Q) (hx.pos Nat.card_pos.ne') hQ
    exact ⟨z,hz,hz',outerNeeded hx Q (Or.inr ho) hw⟩
  central := centralCase
  exceptional := fun hn h3 h5 _ => fiveKernels hn h3 h5

universe u

theorem reduce (exclude : ∀ n b, Model n b → False) (n : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n →
      Odd (Nat.card G) → Nat.card G ≤ 442368 → Group.IsSolvable G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G instG finG hn ho hl
    by_contra bad
    have ng : Nontrivial G := by
      rcases subsingleton_or_nontrivial G with h | h
      · exact (bad inferInstance).elim
      exact h
    have sub (H : Subgroup G) (hh : H ≠ ⊤) : Group.IsSolvable H := by
      have ht := card_lt_of_lt (lt_top_iff_ne_top.mpr hh)
      rw [card_top] at ht
      exact ih _ (ht.trans_eq hn) H rfl (Odd.of_dvd_nat ho H.card_subgroup_dvd_card)
        (ht.le.trans hl)
    have simple : IsSimpleGroup G := by
      refine ⟨?_⟩
      intro H hH
      by_cases hb : H = ⊥
      · exact Or.inl hb
      by_cases ht : H = ⊤
      · exact Or.inr ht
      have hq := quotient_lt H hb
      have := sub H ht
      have : Group.IsSolvable (G ⧸ H) := ih _ (hq.trans_eq hn) (G ⧸ H) rfl
        (Odd.of_dvd_nat ho H.index_dvd_card) (hq.le.trans hl)
      exact (bad (Group.isSolvable_of_subgroup_quotient H)).elim
    have : Minimal G :=
      { toIsSimpleGroup := simple, bad := bad, sub := sub, odd := Nat.odd_iff.mp ho }
    exact exclude _ _ (minimalModel hl)

end Kourovka2052
