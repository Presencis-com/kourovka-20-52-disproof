module

public import Kourovka2052.Fusion

@[expose] public section

/-! The two centralizer tests. At order 204525, two different kernels of index
at most three already have a nontrivial intersection in a group of order 81. -/

namespace Kourovka2052
open Subgroup

variable {G : Type*} [Group G] [Finite G] {p a : ℕ}

lemma actionKernel {X D : Subgroup G} (h : X ≤ normalizer (D : Set G))
    [Fact p.Prime] (hc : Nat.card D = p^a) :
    ∃ K : Subgroup X, K.index ∣ weight p a ∧
      ∀ u ∈ K, (u : G) ∈ centralizer (D : Set G) := by
  have := autoFinite D
  let f := D.normalizerMonoidHom.comp (inclusion h)
  refine ⟨f.ker, ?_, ?_⟩
  · rw [index_ker]
    exact f.range.card_subgroup_dvd_card.trans (autoWeight hc)
  intro u hu
  have he : inclusion h u ∈ D.normalizerMonoidHom.ker := hu
  rw [normalizerMonoidHom_ker] at he
  exact he

lemma pickPrime [hp : Fact p.Prime] {H : Subgroup G} (hd : p ∣ Nat.card H) :
    ∃ X : Subgroup G, X ≤ H ∧ Nat.card X = p := by
  obtain ⟨K,hK⟩ := Sylow.exists_subgroup_card_pow_prime p (n := 1)
    (show p ^ 1 ∣ Nat.card H by rwa [pow_one])
  exact ⟨K.map H.subtype, map_subtype_le _, by rw [card_subtype, hK, pow_one]⟩

variable [Minimal G]

lemma centralProper [Fact p.Prime] {X : Subgroup G} (hc : Nat.card X = p) :
    centralizer (X : Set G) ≠ ⊤ := by
  have hne : X ≠ ⊥ := X.one_lt_card_iff_ne_bot.mp (hc.symm ▸ (Fact.out (p := p.Prime)).one_lt)
  have hX : IsPGroup p X := IsPGroup.of_card (n := 1) (by rwa [pow_one])
  exact fun e => normProper hX hne
    (top_le_iff.mp (e.ge.trans (centralizer_le_normalizer _)))

lemma centralCase (x y : Factor) (hx : x.Real (Nat.card G)) (hy : y.Real (Nat.card G))
    (ha : x.a = 2) (hb : y.a = 1) (hne : x.p ≠ y.p)
    (hd : x.p ∣ Nat.card G / counts G y.p) (hp : ¬ x.p ∣ y.p - 1) :
    ∃ h, localOrder (Nat.card G) (counts G) h ∧ x.q * y.p ∣ h := by
  have : Fact x.p.Prime := ⟨hx.1⟩
  have : Fact y.p.Prime := ⟨hy.1⟩
  let R : Sylow y.p G := default
  rw [← normSize R] at hd
  obtain ⟨X,hX,hc⟩ := pickPrime hd
  have hr := sylowSize hy R
  unfold Factor.q at hr
  rw [hb] at hr
  obtain ⟨K,hK,hf⟩ := actionKernel (D := R.1) hX hr
  have ht : K = ⊤ := by
    have hk : K.index ∣ y.p - 1 := by simpa [weight, strip] using hK
    apply index_eq_one.mp
    exact Nat.eq_one_of_dvd_coprimes (hx.1.coprime_iff_not_dvd.mpr hp)
      (hc ▸ K.index_dvd_card) hk
  have hR : R.1 ≤ centralizer (X : Set G) :=
    le_centralizer_iff.mp (show X ≤ centralizer (R.1 : Set G) from
      fun u hu => hf ⟨u,hu⟩ (ht.ge (mem_top _)))
  have hxp : IsPGroup x.p X := IsPGroup.of_card (n := 1) (by rwa [pow_one])
  obtain ⟨P,hP⟩ := hxp.exists_le_sylow
  have hle : P.1 ≤ centralizer (X : Set G) :=
    (le_centralizer_iff_isMulCommutative.mpr (smallAbelian hx P ha.le)).trans (centralizer_le hP)
  have hcop : x.q.Coprime y.p := ((Nat.coprime_primes hx.1 hy.1).mpr hne).pow_left _
  refine ⟨_, validLocal (centralProper hc), hcop.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
  · rw [← sylowSize hx P]
    exact card_dvd_of_le hle
  rw [pow_one] at hr
  rw [← hr]
  exact card_dvd_of_le hR

lemma realPower (p a n : ℕ) (hp : p.Prime) (hd : p ∣ n)
    (h : p ^ a ∣ n) (hh : ¬ p ^ (a+1) ∣ n) : (Factor.mk p a).Real n := by
  have hn : n ≠ 0 := by rintro rfl; exact hh (dvd_zero _)
  exact ⟨hp, hd, le_antisymm ((hp.pow_dvd_iff_le_factorization hn).mp h)
    (Nat.le_of_not_gt fun ht => hh ((hp.pow_dvd_iff_le_factorization hn).mpr ht))⟩

lemma uniqueFive (hn : Nat.card G = 204525) (hb : counts G 5 = 101)
    {X : Subgroup G} (hc : Nat.card X = 3) (R S : Sylow 5 G)
    (hr : R.1 ≤ centralizer (X : Set G)) (hs : S.1 ≤ centralizer (X : Set G)) : R = S := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hx : (Factor.mk 5 2).Real (Nat.card G) := by
    rw [hn]
    exact realPower _ _ _ (by decide) (by decide) (by decide) (by decide)
  let H := centralizer (X : Set G)
  let V := normalizer (R : Set G) ⊓ H
  have hX : X ≤ V := by
    have h1 := (isCyclic_of_prime_card hc).isMulCommutative
    exact le_inf ((le_centralizer_iff.mpr hr).trans (centralizer_le_normalizer _))
      (le_centralizer_iff_isMulCommutative.mpr h1)
  have hR : R.1 ≤ V := le_inf le_normalizer hr
  have he : Nat.card R = 25 := sylowSize hx R
  have h75 : 75 ∣ Nat.card V :=
    (show Nat.Coprime 3 25 by decide).mul_dvd_of_dvd_of_dvd
      (hc ▸ card_dvd_of_le hX) (he ▸ card_dvd_of_le hR)
  let v := counts H 5
  have hv : v < 101 := by
    rw [← hb]
    exact (validFull hx (centralProper hc) (show 25 ∣ Nat.card H from he ▸ card_dvd_of_le hr)).2.1
  have hdiv : v ∣ 2727 := by
    have ha : v * Nat.card V = Nat.card H := by
      change counts H 5 * Nat.card (normalizer (R : Set G) ⊓ H : Subgroup G) = _
      rw [← localNormalizer R hr]
      exact Nat.mul_div_cancel' (count_dvd H 5)
    have hd : v * 75 ∣ 204525 := by
      refine (mul_dvd_mul_left v h75).trans ?_
      rw [ha, ← hn]
      exact H.card_subgroup_dvd_card
    exact (mul_dvd_mul_iff_right (show (75 : ℕ) ≠ 0 by decide)).mp
      (show v * 75 ∣ 2727 * 75 from hd)
  have test : ∀ i ∈ List.range 101, i ∣ 2727 → i % 5 = 1 → i = 1 := by decide +kernel
  have hu := test v (List.mem_range.mpr hv) hdiv (mod_count H 5)
  have : Subsingleton (Sylow 5 H) := (Nat.card_eq_one_iff_unique.mp hu).1
  exact Sylow.subtype_injective (Subsingleton.elim (R.subtype hr) (S.subtype hs))

lemma fiveKernels (hn : Nat.card G = 204525) (hb : counts G 3 = 505)
    (hc : counts G 5 = 101) : False := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h3 : (Factor.mk 3 4).Real (Nat.card G) := by
    rw [hn]
    exact realPower _ _ _ (by decide) (by decide) (by decide) (by decide)
  have h5 : (Factor.mk 5 2).Real (Nat.card G) := by
    rw [hn]
    exact realPower _ _ _ (by decide) (by decide) (by decide) (by decide)
  let R : Sylow 5 G := default
  let H := normalizer (R : Set G)
  have hH : Nat.card H = 2025 := by
    change Nat.card (normalizer (R : Set G)) = 2025
    rw [normSize R, hn, hc]
  obtain ⟨P,hP⟩ := existsInside h3 (H := H) (by rw [hH]; decide)
  have hp : Nat.card P = 81 := sylowSize h3 P
  have hnP : Nat.card (normalizer (P : Set G)) = 405 := by rw [normSize P, hn, hb]
  have hne : ¬ normalizer (P : Set G) ≤ H := by
    intro he
    have hl := localNormalizer P hP
    rw [inf_of_le_left he, hnP, hH] at hl
    have hd := count_dvd H 3
    rw [hH] at hd
    have hm := mod_count H 3
    have hm' : 2025 = 405 * counts H 3 := by rw [← hl]; exact (Nat.div_mul_cancel hd).symm
    change counts H 3 % 3 = 1 at hm
    omega
  obtain ⟨g,hg,hg'⟩ := Set.not_subset.mp (show ¬ (normalizer (P : Set G) : Set G) ⊆ H from hne)
  let S := g • R
  have hSR : S ≠ R := fun e => hg' (Sylow.smul_eq_iff_mem_normalizer.mp e)
  have hS : P.1 ≤ normalizer (S : Set G) := by
    intro u hu
    have hgu : g⁻¹ * u * g ∈ P.1 := by
      exact (mem_set_normalizer_iff''.mp hg u).mp hu
    have hm := (Sylow.smul_eq_iff_mem_normalizer (P := R) (g := g⁻¹ * u * g)).mpr (hP hgu)
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    change u • g • R = g • R
    rw [← mul_smul, show u*g = g * (g⁻¹ * u * g) by group, mul_smul, hm]
  have small (T : Sylow 5 G) (ht : P.1 ≤ normalizer (T : Set G)) :
      ∃ K : Subgroup P, K.index ≤ 3 ∧ ∀ u ∈ K, (u : G) ∈ centralizer (T : Set G) := by
    obtain ⟨K,hK,he⟩ := actionKernel (D := T.1) ht (show Nat.card T = 5^2 from sylowSize h5 T)
    refine ⟨K, ?_, he⟩
    exact Nat.le_of_dvd (by decide : 0 < 3) (show K.index ∣ Nat.gcd 81 (weight 5 2) from
      Nat.dvd_gcd (hp ▸ K.index_dvd_card) hK)
  obtain ⟨A,hA,ha⟩ := small R hP
  obtain ⟨B,hB,hb'⟩ := small S hS
  let K := A ⊓ B
  have hi : K.index ≤ 9 := (index_inf_le (H := A) (K := B)).trans (Nat.mul_le_mul hA hB)
  have hd : 3 ∣ Nat.card (K.map P.1.subtype) := by
    rw [card_subtype]
    refine ((P.isPGroup.to_subgroup K).card_eq_or_dvd).resolve_left fun e => ?_
    have ht := K.index_mul_card
    rw [e, mul_one, hp] at ht
    omega
  obtain ⟨X,hX,hc'⟩ := pickPrime hd
  apply hSR
  apply uniqueFive hn hc hc'
  · apply le_centralizer_iff.mp
    intro u hu
    obtain ⟨k,hk,rfl⟩ := hX hu
    exact hb' k hk.2
  apply le_centralizer_iff.mp
  intro u hu
  obtain ⟨k,hk,rfl⟩ := hX hu
  exact ha k hk.1

end Kourovka2052
