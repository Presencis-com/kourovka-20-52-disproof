module

public import Kourovka2052.Intersections

@[expose] public section

/-! Control of element fusion. Two Sylows containing the same element are joined
through larger intersections, using the kernel of the action on their intersection.
The focal subgroup theorem then forces an outer automorphism. -/

namespace Kourovka2052
open Subgroup MulAction
open scoped Pointwise commutatorElement

variable {G : Type*} [Group G] [Finite G] {p : ℕ} {x : Factor}

def Linked (P Q : Sylow p G) (u : G) : Prop :=
  ∃ g ∈ centralizer ({u} : Set G), g • P = Q

omit [Finite G] in
lemma Linked.trans {P Q T : Sylow p G} {u : G}
    (h : Linked P Q u) (h' : Linked Q T u) : Linked P T u := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  exact ⟨b*a, mul_mem hb ha, mul_smul ..⟩

lemma kernelMoves [Fact p.Prime] {L : Type*} [Group L] (f : G →* L)
    (h : Nat.card (Sylow p f.range) = 1) (R S : Sylow p G) :
    ∃ k ∈ f.ker, k • R = S := by
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨g,hg⟩ := exists_smul_eq G R S
  have ht := lift_sylow f.rangeRestrict_surjective R h
  rw [sup_comm] at ht
  obtain ⟨k,hk,a,ha,rfl⟩ := mem_sup_of_normal_left.mp (ht.ge (mem_top g))
  rw [mul_smul, Sylow.smul_eq_iff_mem_normalizer.mpr ha] at hg
  exact ⟨k, MonoidHom.mem_ker.mpr (congrArg Subtype.val
    (MonoidHom.mem_ker.mp hk)), hg⟩

lemma localMove (hx : x.Real (Nat.card G)) (ho : ¬ obstruction (Nat.card G) x)
    {P : Sylow x.p G} {D : Subgroup G} (hD : D < P.1)
    (R S : Sylow x.p (normalizer (D : Set G))) :
    ∃ k : normalizer (D : Set G), k.val ∈ centralizer (D : Set G) ∧ k • R = S := by
  have : Fact x.p.Prime := ⟨hx.1⟩
  have := autoFinite D
  let f := D.normalizerMonoidHom
  have h : Nat.card (Sylow x.p f.range) = 1 := by
    by_contra hn
    obtain ⟨i,hi⟩ := IsPGroup.iff_card.mp (P.isPGroup.to_le hD.le)
    have hlt := card_lt_of_lt hD
    rw [hi, sylowSize hx P, Factor.q] at hlt
    have hv := count_dvd f.range x.p
    exact ho ⟨i, (Nat.pow_lt_pow_iff_right hx.1.one_lt).mp hlt, _,
      hv.trans ((card_range_dvd f).trans (card_subgroup_dvd_card _)),
      Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.card_pos.ne', hn⟩,
      mod_count f.range x.p,
      hv.trans (f.range.card_subgroup_dvd_card.trans (autoWeight hi))⟩
  obtain ⟨k,hk,he⟩ := kernelMoves f h R S
  change k ∈ D.normalizerMonoidHom.ker at hk
  rw [normalizerMonoidHom_ker] at hk
  exact ⟨k,hk,he⟩

lemma linkedAll (hx : x.Real (Nat.card G)) (ho : ¬ obstruction (Nat.card G) x)
    (P Q : Sylow x.p G) (u : G) (hu : u ∈ meet P Q) : Linked P Q u := by
  have : Fact x.p.Prime := ⟨hx.1⟩
  suffices stronger : ∀ n : ℕ, ∀ A B : Sylow x.p G,
      Nat.card G - Nat.card (meet A B) = n → u ∈ meet A B → Linked A B u from
    stronger _ P Q rfl hu
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B hn hu'
    by_cases he : A = B
    · exact ⟨1, one_mem _, (one_smul _ _).trans he⟩
    let D := meet A B
    let H := normalizer (D : Set G)
    have ha : D < A.1 := meet_lt A B he
    have hb : D < B.1 := by rw [show D = meet B A from inf_comm _ _]; exact meet_lt B A (Ne.symm he)
    obtain ⟨R,hr⟩ := (A.isPGroup.comap_subtype (K := H)).exists_le_sylow
    obtain ⟨S,hs⟩ := (B.isPGroup.comap_subtype (K := H)).exists_le_sylow
    obtain ⟨k,hk,hk'⟩ := localMove hx ho ha R S
    obtain ⟨T,ht⟩ := R.exists_comap_subtype_eq
    have ht' : S.1 ≤ (k.val • T : Sylow x.p G).1.subgroupOf H := by
      rw [← hk']
      rintro _ ⟨a, ha', rfl⟩
      exact ⟨a.val, ht.ge ha', rfl⟩
    have step (U V : Sylow x.p G) (hlt : Nat.card D < Nat.card (meet U V))
        (huv : u ∈ meet U V) : Linked U V u := by
      have hm := (meet U V).card_le_card_group
      change Nat.card G - Nat.card D = n at hn
      exact ih (Nat.card G - Nat.card (meet U V)) (by omega) U V rfl huv
    have huH : u ∈ H := D.le_normalizer hu'
    have hT : u ∈ T := ht.ge (hr (show (⟨u,huH⟩ : H) ∈ A.1.comap H.subtype from hu'.1))
    have hkT : u ∈ (k.val • T : Sylow x.p G) :=
      ht' (hs (show (⟨u,huH⟩ : H) ∈ B.1.comap H.subtype from hu'.2))
    have l := step A T (climb ha hr ht.ge) ⟨hu'.1,hT⟩
    have r := step (k.val • T) B (by
      rw [meet, inf_comm]; exact climb hb hs ht') ⟨hkT,hu'.2⟩
    exact l.trans (Linked.trans ⟨k.val, centralizer_le (Set.singleton_subset_iff.mpr hu') hk, rfl⟩ r)

lemma controlled (hx : x.Real (Nat.card G)) (P : Sylow x.p G)
    (h : IsMulCommutative P ∨ ¬ obstruction (Nat.card G) x)
    (u g : G) (hu : u ∈ P) (hg : g * u * g⁻¹ ∈ P) :
    ∃ t ∈ normalizer (P : Set G), g * u * g⁻¹ = t * u * t⁻¹ := by
  have : Fact x.p.Prime := ⟨hx.1⟩
  rcases h with h | h
  · obtain ⟨a,ha,he⟩ := P.conj_eq_normalizer_conj_of_mem u g⁻¹ hu (by rwa [inv_inv])
    rw [inv_inv] at he
    exact ⟨a⁻¹, inv_mem ha, by rwa [inv_inv]⟩
  obtain ⟨k,hk,he⟩ := linkedAll hx h (g • P) P (g * u * g⁻¹) ⟨⟨u,hu,rfl⟩,hg⟩
  refine ⟨k*g, Sylow.smul_eq_iff_mem_normalizer.mp (by rw [mul_smul, he]), ?_⟩
  calc
    _ = k * (g * u * g⁻¹) * k⁻¹ := by
      rw [mem_centralizer_singleton_iff.mp hk, mul_inv_cancel_right]
    _ = _ := by group

variable [Minimal G]

lemma outerNeeded (hx : x.Real (Nat.card G)) (P : Sylow x.p G)
    (h : IsMulCommutative P ∨ ¬ obstruction (Nat.card G) x) {w : ℕ}
    (hw : Nat.card (MulAut P) ∣ w) : outer (Nat.card G) (counts G) x w := by
  have : Fact x.p.Prime := ⟨hx.1⟩
  have := autoFinite P
  let H := normalizer (P : Set G)
  let R := P.subtype (show P.1 ≤ H from le_normalizer)
  let f := P.1.normalizerMonoidHom
  intro hc
  have hi : R.1.index = Nat.card G / counts G x.p / x.q := by
    rw [index_eq_card_div]
    have he : Nat.card R = x.q := by
      change Nat.card (P.1.subgroupOf H) = _
      rw [cardRestrict, inf_of_le_left (show P.1 ≤ H from le_normalizer), sylowSize hx P]
    rw [he]
    exact congrArg (· / x.q) (normSize P)
  have ht : R.1 ⊔ f.ker = ⊤ := by
    apply index_eq_one.mp
    apply Nat.eq_one_of_dvd_coprimes (show R.1.index.Coprime w by rw [hi]; exact hc)
    · exact index_dvd_of_le le_sup_left
    exact (index_dvd_of_le (show f.ker ≤ R.1 ⊔ f.ker from le_sup_right)).trans
      (by rw [index_ker]; exact f.range.card_subgroup_dvd_card.trans hw)
  have hf : P.1.focalSubgroup ≤ ⁅P.1,P.1⁆ := by
    rw [focalSubgroup_def, closure_le]
    rintro _ ⟨hmem,u,hu,g,rfl⟩
    have hg : g * u * g⁻¹ ∈ P := by
      have e : g * u * g⁻¹ = ⁅u,g⁆⁻¹ * u := by rw [commutatorElement_def]; group
      rw [e]
      exact P.1.mul_mem (P.1.inv_mem hmem) hu
    obtain ⟨t,ht',he⟩ := controlled hx P h u g hu hg
    obtain ⟨a,ha,k,hk,he'⟩ := mem_sup_of_normal_right.mp
      (ht.ge (mem_top (⟨t,ht'⟩ : H)))
    change k ∈ P.1.normalizerMonoidHom.ker at hk
    rw [normalizerMonoidHom_ker] at hk
    have hku : u * k.val = k.val * u := hk u hu
    have he'' : a.val * k.val = t := congrArg Subtype.val he'
    have hx' : ⁅u,g⁆ = ⁅u,a.val⁆ := by
      calc
        _ = u * (g * u * g⁻¹)⁻¹ := by rw [commutatorElement_def]; group
        _ = u * (a.val * (k.val * u * k.val⁻¹) * a.val⁻¹)⁻¹ := by
          rw [he, ← he'']; group
        _ = _ := by rw [← hku, mul_inv_cancel_right, commutatorElement_def]; group
    rw [hx']
    exact commutator_mem_commutator hu (show a.val ∈ P.1 from ha)
  have hg : _root_.commutator G = ⊤ := by
    rcases (show (_root_.commutator G).Normal from inferInstance).eq_bot_or_eq_top with e | e
    · have := (commutator_eq_bot_iff G).mp e
      exact (Minimal.bad (G := G) inferInstance).elim
    exact e
  rw [← Subgroup.commutator_inf_eq_focalSubgroup P, hg, top_inf_eq] at hf
  have := Minimal.sub P.1 (pProper P.isPGroup)
  have : Nontrivial P := P.1.nontrivial_iff_ne_bot.mpr (P.ne_bot_of_dvd_card hx.2.1)
  have hl := Group.IsSolvable.commutator_lt_top_of_nontrivial P.1
  rw [← map_subtype_lt_map_subtype, map_subtype_commutator, Subgroup.map_top, range_subtype] at hl
  exact hl.not_ge hf

lemma smallChoice (hx : x.Real (Nat.card G)) (ha : x.a ≤ 2) :
    Nat.gcd (Nat.card G / counts G x.p) (x.q - 1) ≠ 1 := by
  have : Fact x.p.Prime := ⟨hx.1⟩
  let P : Sylow x.p G := default
  have ho := outerNeeded hx P (Or.inl (smallAbelian hx P ha)) (autoWeight (p := x.p) (a := x.a) (sylowSize hx P))
  let H := normalizer (P : Set G)
  let R := P.subtype (show P.1 ≤ H from le_normalizer)
  have he : Nat.card R = x.q := by
    change Nat.card (P.1.subgroupOf H) = _
    rw [cardRestrict, inf_of_le_left (show P.1 ≤ H from le_normalizer), sylowSize hx P]
  have hI : R.1.index = Nat.card G / counts G x.p / x.q := by
    rw [index_eq_card_div, he]; exact congrArg (· / x.q) (normSize P)
  intro hc
  have hcop : R.1.index.Coprime (x.q - 1) :=
    Nat.Coprime.coprime_dvd_left R.1.index_dvd_card
      (show Nat.Coprime (Nat.card (normalizer (P : Set G))) (x.q - 1) by
        rw [normSize P]
        exact hc)
  apply ho
  rw [← hI]
  change Nat.Coprime _ (weight x.p x.a)
  have hp : R.1.index.Coprime x.p := (hx.1.coprime_iff_not_dvd.mpr R.not_dvd_index).symm
  have hpos := hx.pos Nat.card_pos.ne'
  unfold Factor.q at hcop
  rcases show x.a = 1 ∨ x.a = 2 by omega with e | e
  · rw [e] at hcop
    rw [e, weight, strip, strip, pow_zero, mul_one]
    exact hcop
  rw [e] at hcop
  have hsub : x.p ^ 2 - x.p ∣ x.p * (x.p ^ 2 - 1) := by
    refine ⟨x.p + 1, ?_⟩
    have := hx.1.two_le
    zify [show 1 ≤ x.p ^ 2 by nlinarith, show x.p ≤ x.p ^ 2 by nlinarith]
    ring
  rw [e, weight, strip, strip, strip, pow_zero, pow_one, mul_one]
  exact hcop.mul_right ((hp.mul_right hcop).coprime_dvd_right hsub)

end Kourovka2052
