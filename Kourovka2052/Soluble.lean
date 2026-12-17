module

public import Kourovka2052.Model

@[expose] public section

/-! A small consequence of the soluble Sylow count restriction.
A nontrivial count has a nontrivial prime-power divisor congruent to one. -/

namespace Kourovka2052

open Subgroup
open scoped commutatorElement

universe u
variable {G : Type u} [Group G] [Finite G] {p : ℕ}

lemma quotient_lt (H : Subgroup G) (h : H ≠ ⊥) : Nat.card (G ⧸ H) < Nat.card G := by
  change H.index < _
  calc
    H.index = H.index * 1 := (mul_one _).symm
    _ < H.index * Nat.card H :=
      Nat.mul_lt_mul_of_pos_left (H.one_lt_card_iff_ne_bot.mpr h)
        (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)
    _ = _ := H.index_mul_card

lemma solubleNormal [Group.IsSolvable G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ ∃ r, Nat.Prime r ∧ IsPGroup r N := by
  obtain ⟨k, hk⟩ := (inferInstance : Group.IsSolvable G).solvable
  have last : ∃ i, Subgroup.derivedSeries G i ≠ ⊥ ∧ Subgroup.derivedSeries G (i + 1) = ⊥ := by
    induction k with
    | zero => exact (top_ne_bot hk).elim
    | succ k ih =>
      by_cases h : Subgroup.derivedSeries G k = ⊥
      · exact ih h
      exact ⟨k, h, hk⟩
  obtain ⟨i, hi, hi'⟩ := last
  let A := Subgroup.derivedSeries G i
  change ⁅A,A⁆ = ⊥ at hi'
  have ha : IsMulCommutative A := commutator_self_eq_bot_iff.mp hi'
  have ha' : 1 < Nat.card A := A.one_lt_card_iff_ne_bot.mpr hi
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd ha'.ne'
  have : Fact r.Prime := ⟨hr⟩
  let R : Sylow r A := Classical.choice inferInstance
  have : R.1.Characteristic := R.characteristic_of_normal R.1.normal_of_isMulCommutative
  refine ⟨R.1.map A.subtype, inferInstance, ?_, r, hr, R.isPGroup.map _⟩
  rw [← one_lt_card_iff_ne_bot, card_subtype]
  exact R.1.one_lt_card_iff_ne_bot.mpr (R.ne_bot_of_dvd_card hd)

lemma mod_count (G : Type u) [Group G] [Finite G] (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (Sylow p G) % p = 1 :=
  (show Nat.card (Sylow p G) % p = 1 % p from card_sylow_modEq_one p G).trans
    (Nat.mod_eq_of_lt hp.out.one_lt)

lemma count_dvd (G : Type u) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    Nat.card (Sylow p G) ∣ Nat.card G := by
  let P : Sylow p G := Classical.choice inferInstance
  rw [P.card_eq_index_normalizer]
  exact index_dvd_card _

lemma image_count_dvd {L : Type*} [Group L] [Finite L] {f : G →* L}
    (hf : Function.Surjective f) (P : Sylow p G) [Fact p.Prime] :
    Nat.card (Sylow p L) ∣ Nat.card (Sylow p G) := by
  rw [(P.mapSurjective hf).card_eq_index_normalizer, P.card_eq_index_normalizer]
  exact (index_dvd_of_le (le_normalizer_map (H := P.1) f)).trans
    ((normalizer (P : Set G)).index_map_dvd hf)

lemma lift_sylow {L : Type*} [Group L] [Finite L] {f : G →* L}
    (hf : Function.Surjective f) (P : Sylow p G) [Fact p.Prime]
    (h : Nat.card (Sylow p L) = 1) :
    normalizer (P : Set G) ⊔ f.ker = ⊤ := by
  have him : (P.1.map f).Normal := by
    apply normalizer_eq_top_iff.mp
    apply index_eq_one.mp
    exact (P.mapSurjective hf).card_eq_index_normalizer.symm.trans h
  have hn : (P.1 ⊔ f.ker).Normal := by
    rw [← comap_map_eq]
    exact him.comap f
  have hs := Sylow.normalizer_sup_eq_top' P (N := P.1 ⊔ f.ker) le_sup_left
  rwa [← sup_assoc, sup_of_le_left (show P.1 ≤ normalizer P from le_normalizer)] at hs

lemma solubleDivisor [Fact p.Prime] [Group.IsSolvable G]
    (hb : 1 < Nat.card (Sylow p G)) :
    ∃ d, d ∣ Nat.card (Sylow p G) ∧ IsPrimePow d ∧ d % p = 1 := by
  suffices descend : ∀ n : ℕ, ∀ (L : Type u) [Group L] [Finite L] [Group.IsSolvable L],
      Nat.card L = n → 1 < Nat.card (Sylow p L) →
      ∃ d, d ∣ Nat.card (Sylow p L) ∧ IsPrimePow d ∧ d % p = 1 from
    descend _ G rfl hb
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G instG finG solvG hn hb
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
      (hb.trans_le (Nat.le_of_dvd Nat.card_pos (count_dvd G p)))
    obtain ⟨N, hN, hnN, r, hr, hR⟩ := solubleNormal (G := G)
    let P : Sylow p G := Classical.choice inferInstance
    have hf := QuotientGroup.mk'_surjective N
    by_cases h : Nat.card (Sylow p (G ⧸ N)) = 1
    · have hs := lift_sylow hf P h
      rw [QuotientGroup.ker_mk'] at hs
      have he : N.index = N.relIndex (normalizer (P : Set G)) := by
        rw [← relIndex_top_right, ← hs, relIndex_sup_right]
      have hd : Nat.card (Sylow p G) ∣ Nat.card N := by
        rw [P.card_eq_index_normalizer]
        apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero N.index_ne_zero_of_finite)
        rw [N.index_mul_card, ← (normalizer (P : Set G)).index_mul_card, he, mul_comm]
        exact mul_dvd_mul_left _ (relIndex_dvd_card ..)
      have : Fact r.Prime := ⟨hr⟩
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hR
      rw [hk] at hd
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hr).mp hd
      refine ⟨_, dvd_rfl, (isPrimePow_nat_iff _).mpr ⟨r, j, hr, ?_, hj.symm⟩, mod_count G p⟩
      exact Nat.pos_of_ne_zero fun hz => hb.ne' (by rw [hj, hz, pow_zero])
    · have hlt := quotient_lt N hnN
      rw [hn] at hlt
      have h1 : 1 < Nat.card (Sylow p (G ⧸ N)) :=
        Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.card_pos.ne', h⟩
      obtain ⟨d, hd, hr', hm⟩ := ih _ hlt (G ⧸ N) rfl h1
      exact ⟨d, hd.trans (image_count_dvd hf P), hr', hm⟩

lemma forbiddenCounts (p v : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (hm : v % p = 1)
    (h : 1 < v → ∃ d, d ∣ v ∧ IsPrimePow d ∧ d % p = 1) :
    v ≠ 15 ∧ v ≠ 21 := by
  suffices ¬ (v = 15 ∨ v = 21) from not_or.mp this
  intro hv
  have hv' : 1 < v := by omega
  have hp' : p ≤ 21 := by
    by_contra! he
    rw [Nat.mod_eq_of_lt (show v < p by omega)] at hm
    omega
  obtain ⟨d, hd, hq, he⟩ := h hv'
  have hd' := Nat.le_of_dvd (by omega : 0 < v) hd
  have ht : ∀ a ∈ List.range 22, ∀ t ∈ List.range 22,
      Nat.Prime a → a ≠ 2 → IsPrimePow t → t % a = 1 →
      ¬ ((15 % a = 1 ∧ t ∣ 15) ∨ (21 % a = 1 ∧ t ∣ 21)) := by decide +kernel
  apply ht p (List.mem_range.mpr (by omega)) d (List.mem_range.mpr (by omega)) hp h2 hq he
  rcases hv with rfl | rfl
  · exact Or.inl ⟨hm, hd⟩
  exact Or.inr ⟨hm, hd⟩

end Kourovka2052
