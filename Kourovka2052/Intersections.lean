module

public import Kourovka2052.Actions

@[expose] public section

/-! The maximal-intersection argument. Each ordered pair determines its intersection,
so different conjugates of the intersection contribute disjoint sets of pairs. -/

namespace Kourovka2052
open Subgroup MulAction
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

abbrev meet (P Q : Sylow p G) := P.1 ⊓ Q.1

omit [Finite G] in
lemma meet_lt (P Q : Sylow p G) (h : P ≠ Q) : meet P Q < P.1 := by
  exact lt_of_le_of_ne inf_le_left fun e =>
    h (Sylow.ext (P.maximal_isPGroup.eq_of_ge Q.isPGroup (e.ge.trans inf_le_right)).symm)

omit [Finite G] in
lemma cardRestrict (A H : Subgroup G) :
    Nat.card (A.subgroupOf H) = Nat.card (A ⊓ H : Subgroup G) := by
  rw [← card_subtype H, subgroupOf_map_subtype]

lemma primeGrowth [hp : Fact p.Prime] {A B : Subgroup G} (h : A < B) (hb : IsPGroup p B) :
    Nat.card A * p ∣ Nat.card B := by
  obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp (hb.to_le h.le)
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp hb
  have he := card_lt_of_lt h
  rw [hi, hj] at he ⊢
  rw [← pow_succ]
  exact pow_dvd_pow p ((Nat.pow_lt_pow_iff_right hp.out.one_lt).mp he)

lemma climb [hp : Fact p.Prime] {P : Sylow p G} {D : Subgroup G} (hd : D < P.1)
    {R : Sylow p (normalizer (D : Set G))}
    (hr : P.1.subgroupOf (normalizer D) ≤ R.1)
    {T : Sylow p G} (ht : R.1 ≤ T.1.subgroupOf (normalizer D)) :
    Nat.card D < Nat.card (meet P T) := by
  let H := normalizer (D : Set G)
  obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp (P.isPGroup.to_le hd.le)
  have h1 := primeGrowth hd P.isPGroup
  rw [hi, ← pow_succ] at h1
  have h2 : Nat.card (D.subgroupOf P.1) = p^i := by
    rw [cardRestrict, inf_of_le_left hd.le, hi]
  have h3 := Sylow.prime_pow_dvd_card_normalizer h1 h2
  rw [← subgroupOf_normalizer_eq hd.le, cardRestrict, inf_comm] at h3
  have h4 : P.1 ⊓ H ≤ meet P T :=
    le_inf inf_le_left fun a ha => ht (hr (show (⟨a, ha.2⟩ : H) ∈ P.1.subgroupOf H from ha.1))
  rw [hi]
  exact (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self i)).trans_le
    (Nat.le_of_dvd Nat.card_pos (h3.trans (card_dvd_of_le h4)))

omit [Finite G] in
lemma stabilizerCard (P Q : Sylow p G) :
    Nat.card (stabilizer P.1 Q) = Nat.card (meet P Q) := by
  have he : stabilizer P.1 Q = (normalizer (Q : Set G)).subgroupOf P.1 := by
    ext g
    exact Sylow.smul_eq_iff_mem_normalizer (g := (g : G))
  rw [he, cardRestrict, inf_comm, P.isPGroup.inf_normalizer_sylow Q]

lemma maximalDiv [hp : Fact p.Prime] (P : Sylow p G) (D : Subgroup G)
    (hd : IsPGroup p D) (hmax : ∀ A B : Sylow p G, A ≠ B →
      Nat.card (meet A B) ≤ Nat.card D) :
    Nat.card P ∣ (counts G p - 1) * Nat.card D := by
  have hs (g : P.1) (Q : Sylow p G) (hQ : Q ∈ ({P} : Set (Sylow p G))ᶜ) :
      g • Q ∈ ({P} : Set (Sylow p G))ᶜ := by
    have he : g • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer g.2)
    exact fun h => hQ (MulAction.injective g (Eq.trans h he.symm))
  let s : Set (Sylow p G) := ({P} : Set (Sylow p G))ᶜ
  have he : Nat.card s = counts G p - 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, counts]
  rw [← he]
  apply orbitSum _ hs
  intro Q hQ
  have hle := hmax P Q (Ne.symm (show Q ≠ P from hQ))
  obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp (P.isPGroup.to_inf_left (K := Q.1))
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp hd
  have hdiv : Nat.card (stabilizer P.1 Q) ∣ Nat.card D := by
    rw [stabilizerCard, meet, hi, hj]
    unfold meet at hle
    rw [hi, hj] at hle
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle)
  exact (stabilizer P.1 Q).index_mul_card ▸
    mul_dvd_mul_left (stabilizer P.1 Q).index hdiv

abbrev Distinct (X : Type*) := { t : X × X // t.1 ≠ t.2 }

lemma distinctCard (X : Type*) [Finite X] :
    Nat.card (Distinct X) = Nat.card X * (Nat.card X - 1) := by
  let f : X → X × X := fun a => (a,a)
  have he : {t : X × X | t.1 ≠ t.2} = (Set.range f)ᶜ := by
    apply Set.ext
    rintro ⟨a,b⟩
    change a ≠ b ↔ ¬ ∃ x, (x,x) = (a,b)
    constructor
    · rintro hab ⟨x,e⟩
      exact hab ((congrArg Prod.fst e).symm.trans (congrArg Prod.snd e))
    · exact fun hn e => hn ⟨a, by rw [e]⟩
  change Nat.card ({t : X × X | t.1 ≠ t.2} : Set (X × X)) = _
  rw [he, Nat.card_coe_set_eq, Set.ncard_compl, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective (show Function.Injective f from fun _ _ e => congrArg Prod.fst e),
    Nat.card_prod, Nat.mul_sub, mul_one]

lemma pairBound (D : Subgroup G) (f : Sylow p (normalizer (D : Set G)) → Sylow p G)
    (hf : Function.Injective f) (he : ∀ A B, A ≠ B → meet (f A) (f B) = D) :
    let H := normalizer (D : Set G)
    Nat.card G * counts H p * (counts H p - 1) ≤ Nat.card H * counts G p * (counts G p - 1) := by
  let H := normalizer (D : Set G)
  let X := Sylow p H
  let F (c : G ⧸ H) (t : Distinct X) : Distinct (Sylow p G) :=
    ⟨(c.out • f t.val.1, c.out • f t.val.2),
      fun e => t.property (hf (MulAction.injective c.out e))⟩
  have hu (c : G ⧸ H) (t : Distinct X) :
      meet (F c t).val.1 (F c t).val.2 = MulAut.conj c.out • D := by
    change (MulAut.conj c.out • (f t.val.1).1) ⊓
      (MulAut.conj c.out • (f t.val.2).1) = _
    rw [← Subgroup.smul_inf]
    exact congrArg (fun L : Subgroup G => MulAut.conj c.out • L) (he _ _ t.property)
  have hi : Function.Injective (Function.uncurry F) := by
    rintro ⟨c,t⟩ ⟨d,u⟩ (e : F c t = F d u)
    have h : MulAut.conj c.out • D = MulAut.conj d.out • D := by
      rw [← hu c t, ← hu d u, e]
    have hcd : c = d := by
      have hmem : c.out⁻¹ * d.out ∈ H := by
        apply mem_normalizer_iff_map_conj_eq.mpr
        change MulAut.conj (c.out⁻¹ * d.out) • D = D
        rw [map_mul, map_inv, mul_smul, ← h, inv_smul_smul]
      exact c.out_eq'.symm.trans ((QuotientGroup.eq.mpr hmem).trans d.out_eq')
    subst d
    have ht := congrArg Subtype.val e
    have et : t = u := Subtype.ext (Prod.ext
      (hf (MulAction.injective c.out (congrArg Prod.fst ht)))
      (hf (MulAction.injective c.out (congrArg Prod.snd ht))))
    rw [et]
  have hl := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod, distinctCard, distinctCard] at hl
  change H.index * (counts H p * (counts H p - 1)) ≤ counts G p * (counts G p - 1) at hl
  calc
    _ = Nat.card H * (H.index * (counts H p * (counts H p - 1))) := by
      rw [← mul_assoc (Nat.card H), H.card_mul_index, mul_assoc]
    _ ≤ Nat.card H * (counts G p * (counts G p - 1)) := Nat.mul_le_mul_left _ hl
    _ = _ := (mul_assoc ..).symm

lemma intersectionPairs [Minimal G] {x : Factor} (hx : x.Real (Nat.card G)) :
    pairWitness (Nat.card G) (counts G) x (∀ P : Sylow x.p G, IsMulCommutative P) := by
  classical
  have : Fact x.p.Prime := ⟨hx.1⟩
  have hn : Nontrivial (Sylow x.p G) := Finite.one_lt_card_iff_nontrivial.mp (many hx)
  obtain ⟨U,V,hUV⟩ := exists_pair_ne (Sylow x.p G)
  let X := Distinct (Sylow x.p G)
  let m (t : X) := Nat.card (meet t.val.1 t.val.2)
  let _ := Fintype.ofFinite X
  obtain ⟨⟨⟨P,Q⟩,hPQ⟩, _, hm⟩ := Finset.exists_max_image Finset.univ m
    ⟨⟨(U,V), hUV⟩, Finset.mem_univ _⟩
  let D := meet P Q
  let H := normalizer (D : Set G)
  have hmax (A B : Sylow x.p G) (h : A ≠ B) : Nat.card (meet A B) ≤ Nat.card D :=
    hm ⟨(A,B),h⟩ (Finset.mem_univ _)
  have hd : IsPGroup x.p D := P.isPGroup.to_inf_left
  have hdv := maximalDiv P D hd hmax
  rw [sylowSize hx P] at hdv
  by_cases hD : D = ⊥
  · left
    rwa [hD, card_bot, mul_one] at hdv
  right
  have hH : H ≠ ⊤ := normProper hd hD
  have hP : D < P.1 := meet_lt P Q hPQ
  have hQ : D < Q.1 := by rw [show D = meet Q P from inf_comm _ _]; exact meet_lt Q P (Ne.symm hPQ)
  obtain ⟨R,hR⟩ := (P.isPGroup.comap_subtype (K := H)).exists_le_sylow
  obtain ⟨S,hS⟩ := (Q.isPGroup.comap_subtype (K := H)).exists_le_sylow
  obtain ⟨f,hf,he⟩ := extendSylow H x.p
  have he' (T : Sylow x.p H) : T.1 ≤ (f T).1.subgroupOf H := (he T).ge
  have hR' : P = f R := by
    by_contra e
    exact (climb hP hR (he' R)).not_ge (hmax _ _ e)
  have hS' : Q = f S := by
    by_contra e
    exact (climb hQ hS (he' S)).not_ge (hmax _ _ e)
  have hv : 1 < counts H x.p := Finite.one_lt_card_iff_nontrivial.mpr
    ⟨R,S,fun e => hPQ (hR'.trans ((congrArg f e).trans hS'.symm))⟩
  refine ⟨_, _, validLocal hH, validCount hx hH, hv, validFull hx hH, ?_, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := IsPGroup.iff_card.mp hd
    have hg := primeGrowth hP P.isPGroup
    rw [hi, ← pow_succ] at hg
    have hdH := Sylow.prime_pow_dvd_card_normalizer (hg.trans P.1.card_subgroup_dvd_card) hi
    rw [pow_succ, ← hi] at hdH
    exact (mul_dvd_mul_right hdv x.p).trans (by
      rw [mul_assoc, mul_comm (counts G x.p - 1)]
      exact mul_dvd_mul_right hdH _)
  · apply pairBound D f hf
    have hl (T : Sylow x.p H) : D ≤ (f T).1 := by
      have hlocal : IsPGroup x.p (D.subgroupOf H) := hd.comap_subtype
      have hle : D.subgroupOf H ≤ T.1 := hlocal.le_sylow_of_normal T
      exact fun a ha => he' T (hle (show (⟨a, D.le_normalizer ha⟩ : H) ∈ D.subgroupOf H from ha))
    intro A B hab
    exact (eq_of_le_of_card_ge (le_inf (hl A) (hl B)) (hmax _ _ (hf.ne hab))).symm
  · intro ha
    have hle : P.1 ≤ H := by
      refine le_trans ?_ (centralizer_le_normalizer (D : Set G))
      exact (le_centralizer_iff_isMulCommutative.mpr (ha P)).trans (centralizer_le hP.le)
    rw [← sylowSize hx P]
    exact card_dvd_of_le hle

end Kourovka2052
