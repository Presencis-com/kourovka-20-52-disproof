module

public import Kourovka2052.SmallExclusions
public import Kourovka2052.SieveTable

@[expose] public section

/-! The seven and eleven Hall factors in the last two mixed orders. -/

namespace Kourovka2052.Phase2

open Subgroup
open scoped IsMulCommutative

variable {G : Type} [Group G] [Finite G]

lemma comm_of_classes (h : classes G = Nat.card G) : IsMulCommutative G := by
  have hi := (ConjClasses.mk_surjective.bijective_of_nat_card_le h.ge).1
  exact isMulCommutative_iff.mpr fun a b => mul_inv_eq_iff_eq_mul.mp
    (hi (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨a,rfl⟩)).symm)

lemma complement_formula (P S : Subgroup G) [P.Normal]
    (hp : Nat.card P = 7) (he : IsComplement' P S) (hc : Nat.Coprime 7 (Nat.card S))
    (h7 : ¬7 ∣ classes G) (hs : Nat.card S ∣ 2025) :
    ∃ T : Subgroup S, T.Normal ∧ T.index = 3 ∧ classes G = classes S + 2*classes T := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : IsMulCommutative P := (isCyclic_of_prime_card (p := 7) hp).isMulCommutative
  let φ : S →* MulAut P := P.normalizerMonoidHom.comp
    (inclusion (show S ≤ normalizer (P : Set G) by rw [P.normalizer_eq_top]; exact le_top))
  let := Fintype.ofFinite (Pairs S)
  obtain ⟨_,hd,hf⟩ := prime_line (by decide : Nat.Prime 7) hp φ
  have hh := commuting_lifts φ (by rw [hp]; exact hc)
  have eq : P ⋊[φ] S ≃* G := SemidirectProduct.mulEquivSubgroup he
  have : Finite (P ⋊[φ] S) := Finite.of_equiv G eq.symm.toEquiv
  rw [classes_equiv eq,Finset.sum_congr rfl (fun z _ => hf z),
    Finset.sum_add_distrib,sum_units,← Finset.mul_sum,mark_sum] at hh
  have heq := free_formula (q := 7) Nat.card_pos φ.ker.index_dvd_card hd hh
  have hm : φ.ker.index ∣ 3 := Nat.dvd_gcd (φ.ker.index_dvd_card.trans hs) hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hm with h|h
  · rw [h,index_eq_one.mp h,classes_equiv topEquiv] at heq
    change classes G = classes S + 6*classes S at heq
    exact (h7 ⟨classes S,by omega⟩).elim
  rw [h] at heq
  exact ⟨φ.ker,inferInstance,h,heq⟩

lemma abelian675 (P A : Subgroup G) [P.Normal] (hp : Nat.card P = 7) (ha : Nat.card A = 675)
    (hg : Nat.card G = 4725) (hk : classes G = 1125) : classes A = 675 := by
  have he : IsComplement' P A := isComplement'_of_coprime
    (by rw [hp,ha,hg]) (by rw [hp,ha]; decide)
  obtain ⟨T,_,ht,heq⟩ := complement_formula P A hp he
    (by rw [ha]; decide) (by rw [hk]; decide) (by rw [ha]; decide)
  have h₁ := classes_le A
  have h₂ := classes_le T
  rw [card_by_index T,ha,ht] at h₂
  omega

omit [Finite G] in
lemma inner_intersection (T A : Subgroup G) (t : T) :
    innerCent (A.subgroupOf T) t = Nat.card
      ((A ⊓ centralizer ({t.val} : Set G)) ⊓ T : Subgroup G) := by
  let D := centralizer ({t.val} : Set G)
  have he : centralizer ({t} : Set T) = D.subgroupOf T := by
    ext y
    change y ∈ centralizer ({t} : Set T) ↔ y.val ∈ centralizer ({t.val} : Set G)
    simp only [mem_centralizer_singleton_iff, Commute, SemiconjBy]; rw [Subtype.ext_iff]; rfl
  rw [innerCent,he,← card_subtype (A.subgroupOf T),subgroupOf_map_subtype,
    ← card_subtype T,map_inf _ _ _ T.subtype_injective,subgroupOf_map_subtype,subgroupOf_map_subtype]
  apply congrArg (fun U : Subgroup G => Nat.card U)
  change D ⊓ T ⊓ (A ⊓ T) = A ⊓ D ⊓ T
  exact le_antisymm (le_inf (le_inf (inf_le_right.trans inf_le_left)
    (inf_le_left.trans inf_le_left)) (inf_le_left.trans inf_le_right))
    (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right))

lemma three_intersections (A T : Subgroup G) [A.Normal] [T.Normal]
    (hn : Nat.card G = 2025) (ha : A.index = 3) (ht : T.index = 3)
    (hk : classes A = 675) (he : classes G + 2*classes T = 431) : False := by
  have hca : Nat.card A = 675 := by rw [card_by_index A,hn,ha]
  have hct : Nat.card T = 675 := by rw [card_by_index T,hn,ht]
  have : IsMulCommutative A := comm_of_classes (hk.trans hca.symm)
  have hne : ¬ T ≤ A := by
    intro h
    have ht' := eq_of_le_of_card_ge h (by omega)
    rw [ht',hk] at he
    omega
  obtain ⟨a,hat,haa⟩ := Set.not_subset.mp (show ¬(T : Set G) ⊆ A from hne)
  let t : T := ⟨a,hat⟩
  let B := A.subgroupOf T
  have hb : B.index = 3 := by
    have hd := relIndex_dvd_index_of_normal A T
    rw [ha] at hd
    exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left
      (fun h => hne (relIndex_eq_one.mp h))
  have hcb : Nat.card B = 225 := by rw [card_by_index B,hct,hb]
  have : IsMulCommutative B :=
    isMulCommutative_iff.mpr fun x y => Subtype.ext (Subtype.ext
      (congrArg (Subtype.val : A → G) (mul_comm' (⟨x.val.val,x.2⟩ : A) ⟨y.val.val,y.2⟩)))
  have hk' := (classes_comm B).trans hcb
  have hf := prime_formula A (by decide : Nat.Prime 3) ha haa
  have hg := prime_formula B (by decide : Nat.Prime 3) hb (a := t) haa
  have hd := fixed_dvd B t (classes_comm B)
  rw [hk'] at hd
  let F := A ⊓ centralizer ({a} : Set G)
  have hh : fixed A a = T.relIndex F * fixed B t := by
    rw [fixed_abelian,fixed_abelian,inner_intersection,innerCent,← card_subtype A,
      subgroupOf_map_subtype,inf_comm]
    exact rel_card T F
  have hr := relIndex_dvd_index_of_normal T F
  rw [ht] at hr
  have eq : fixed A a + 2*fixed B t = 21 := by omega
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hr with h|h <;> rw [h] at hh
  · rw [show fixed B t = 7 by omega] at hd
    exact (by decide : ¬7 ∣ 225) hd
  omega

theorem exclude269325 (e : Evidence 14175 (.cyclic 3 431 1125)) : False := by
  obtain ⟨H,i,f,s,N,_,hn,hN,hi,hk,hv⟩ := cyclic_data e
  have := hN.1
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 7 H := default
  have hp : Nat.card P = 7 := sylowSize (factor_at (p := 7) (a := 1) (by decide)
    (by decide) (by rw [hn]; decide) (by rw [hn]; decide)) P
  have : P.1.Normal := no_out_normal _ H rfl 7 (by decide) (by
    rw [hn,hk]
    exact quiet_sound (fs := [⟨3,4⟩,⟨5,2⟩,⟨7,1⟩]) (by decide) (by decide)) P
  obtain ⟨S,he,hs⟩ := hall_complement 7 P
  rw [index_eq_card_div,hn,hp] at hs
  change Nat.card S = 2025 at hs
  obtain ⟨T,ht,hit,hform⟩ := complement_formula P.1 S hp he
    (by rw [hs]; decide) (by rw [hk]; decide) (by rw [hs])
  have hpn : P.1 ≤ N := by
    have hd := Nat.dvd_gcd (relIndex_dvd_index_of_normal N P.1) (relIndex_dvd_card N P.1)
    rw [hi,hp] at hd
    exact relIndex_eq_one.mp (Nat.dvd_one.mp hd)
  have hj : S ⊔ N = ⊤ := top_le_iff.mp (he.sup_eq_top.ge.trans
    (sup_le (hpn.trans le_sup_right) le_sup_left))
  have hai : (N.subgroupOf S).index = 3 := by
    change N.relIndex S = _
    rw [← relIndex_sup_right,hj,relIndex_top_right,hi]
  have hca : Nat.card (N.subgroupOf S) = 675 := by rw [card_by_index,hs,hai]
  have hac : Nat.card (S.subgroupOf N) = 675 := by
    rw [← hca,← card_subtype S,← card_subtype N (S.subgroupOf N),
      subgroupOf_map_subtype,subgroupOf_map_subtype,inf_comm]
  have hpa : Nat.card (P.1.subgroupOf N) = 7 :=
    (Nat.card_congr (subgroupOfEquivOfLe hpn).toEquiv).trans hp
  have hka := abelian675 _ _ hpa hac (by rw [card_by_index,hn,hi]) hv
  have heq : classes (N.subgroupOf S) = classes (S.subgroupOf N) := by
    let j : N.subgroupOf S ≃* S.subgroupOf N :=
      { toFun := fun x => ⟨⟨x.val.val,x.2⟩,x.val.2⟩
        invFun := fun x => ⟨⟨x.val.val,x.2⟩,x.val.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact classes_equiv j
  exact three_intersections _ T hs hai hit (heq.trans hka) (hform.symm.trans hk)

lemma common_bound {P S : Type} [CommGroup P] [Group S] [Finite P] [Finite S]
    (φ : S →* MulAut P) (hp : Nat.card P = 1331) (z : Pairs S) :
    Nat.card (Common φ z.val.1 z.val.2) ≤ 121 + 1210*mark φ.ker z := by
  classical
  let C := (delta (φ z.val.1)).ker ⊓ (delta (φ z.val.2)).ker
  have he : Nat.card (Common φ z.val.1 z.val.2) = Nat.card C :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x =>
      and_congr (delta_ker _ x).symm (delta_ker _ x).symm)
  rw [he,mark]
  by_cases h : both φ.ker z
  · rw [ite_eq_left h]
    exact (Nat.le_of_dvd Nat.card_pos C.card_subgroup_dvd_card).trans_eq hp
  rw [ite_eq_right h,mul_zero,add_zero]
  have ht : C ≠ ⊤ := by
    intro ht
    have hh (x : P) : x ∈ C := ht.symm ▸ mem_top _
    exact h ⟨DFunLike.ext _ _ fun x => (delta_ker _ _).mp (hh x).1,
      DFunLike.ext _ _ fun x => (delta_ker _ _).mp (hh x).2⟩
  have hd : C.index ∣ 11^3 := by
    have h' := C.index_dvd_card
    rw [hp] at h'
    exact h'
  have hle : 11 ≤ C.index := PrimeFloor.le (n := 11^3)
    (fun r hr hr' => (Nat.prime_eq_prime_of_dvd_pow hr (by decide) hr').symm.le) hd
      (one_lt_index_of_ne_top ht)
  have hh := (Nat.mul_le_mul_right (Nat.card C) hle).trans_eq (C.index_mul_card.trans hp)
  omega

lemma nonabelian225 {P S : Type} [CommGroup P] [Group S] [Finite P] [Finite S]
    (φ : S →* MulAut P) (hp : Nat.card P = 1331) (hs : Nat.card S = 225)
    (hu : classes S = 33) (hk : classes (P ⋊[φ] S) = 37331) : False := by
  classical
  let := Fintype.ofFinite (Pairs S)
  have hh := commuting_lifts φ (by rw [hp,hs]; decide)
  by_cases h : φ.ker = ⊤
  · have hall (z : Pairs S) : Nat.card (Common φ z.val.1 z.val.2) = 1331 := by
      have h1 : φ z.val.1 = 1 := show z.val.1 ∈ φ.ker by rw [h]; exact mem_top _
      have h2 : φ z.val.2 = 1 := show z.val.2 ∈ φ.ker by rw [h]; exact mem_top _
      have e : Common φ z.val.1 z.val.2 ≃ P :=
        Equiv.subtypeUnivEquiv fun x => by rw [h1,h2]; exact ⟨rfl,rfl⟩
      exact (Nat.card_congr e).trans hp
    rw [Finset.sum_congr rfl (fun z _ => hall z),Finset.sum_const,Finset.card_univ,
      smul_eq_mul,← Nat.card_eq_fintype_card,
      show Nat.card (Pairs S) = classes S * Nat.card S from card_comm_eq_card_conjClasses_mul_card S,
      hs,hu,hk] at hh
    omega
  have hle := Finset.sum_le_sum (s := Finset.univ) fun z _ => common_bound φ hp z
  rw [← hh,hk,Finset.sum_add_distrib,← Finset.mul_sum,mark_sum,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
    show Nat.card (Pairs S) = classes S * Nat.card S from card_comm_eq_card_conjClasses_mul_card S,
    hs,hu] at hle
  have hi := one_lt_index_of_ne_top h
  have hd := φ.ker.index_dvd_card
  rw [hs] at hd
  have hi' : 3 ≤ φ.ker.index := by
    by_contra! hb
    rw [show φ.ker.index = 2 by omega] at hd
    exact (by decide : ¬2 ∣ 225) hd
  have hx : 225 / φ.ker.index ≤ 75 := Nat.div_le_div_left hi' (by decide : 0 < 3)
  have hc := classes_le φ.ker
  rw [card_by_index,hs] at hc
  have := Nat.mul_le_mul hx (hc.trans hx)
  nlinarith

theorem exclude299475 (r : realized 299475 37331) : False := by
  classical
  obtain ⟨G,i,f,s,_,hn,hk⟩ := r
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have hx := factor_at (G := G) (p := 11) (a := 3) (by decide) (by decide)
    (by rw [hn]; decide) (by rw [hn]; decide)
  have hp : Nat.card P = 1331 := sylowSize hx P
  have : P.1.Normal := no_out_normal _ G rfl 11 (by decide) (by
    rw [hn,hk]
    exact quiet_sound (fs := [⟨3,2⟩,⟨5,2⟩,⟨11,3⟩]) (by decide) (by decide)) P
  have hab : IsMulCommutative P := by
    by_contra hh
    have hl : PrimeFloor 11 (Nat.card P) := by
      rw [hp]
      exact fun r hr hd => (Nat.prime_eq_prime_of_dvd_pow hr
        (by decide : Nat.Prime 11) (show r ∣ 11^3 from hd)).symm.le
    have he := center_cap hl (by decide) hh
    have hm := subgroup_mono P.1
    rw [index_eq_card_div,hn,hp,hk] at hm
    rw [hp] at he
    omega
  obtain ⟨S,he,hs⟩ := hall_complement 11 P
  rw [index_eq_card_div,hn,hp] at hs
  change Nat.card S = 225 at hs
  have hcs : classes S ∈ [33,225] := by
    have rr : realized 225 (classes S) :=
      ⟨S,inferInstance,inferInstance,inferInstance,by decide,hs,rfl⟩
    have hv : cert_counts database 225 = [33,225] := by decide +kernel
    rw [← hv]
    exact counts_sound group_laws rr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hcs
  rcases hcs with h|h
  · let φ : S →* MulAut P := P.1.normalizerMonoidHom.comp
      (inclusion (show S ≤ normalizer (P.1 : Set G) by rw [P.1.normalizer_eq_top]; exact le_top))
    have eq : P ⋊[φ] S ≃* G := SemidirectProduct.mulEquivSubgroup he
    have : Finite (P ⋊[φ] S) := Finite.of_equiv G eq.symm.toEquiv
    exact nonabelian225 φ hp hs h ((classes_equiv eq).trans hk)
  have : IsMulCommutative S := comm_of_classes (h.trans hs.symm)
  let Q : Sylow 3 S := default
  have hq : Nat.card Q = 9 := sylowSize (factor_at (p := 3) (a := 2) (by decide)
    (by decide) (by rw [hs]; decide) (by rw [hs]; decide)) Q
  let D := Q.1.map S.subtype
  have hd : Nat.card D = 9 := (card_subtype S Q.1).trans hq
  have hc : D ≤ centralizer (P : Set G) := by
    refine le_of_no_actor D P.1 (by decide : Nat.Prime 11) P.isPGroup (by rw [hd]; decide) ?_
    intro r hr hr'
    rw [hd] at hr'
    rw [Nat.prime_eq_prime_of_dvd_pow hr (by decide : Nat.Prime 3) (show r ∣ 3^2 from hr')]
    apply excludes_sound hx Nat.card_pos.ne'
    rw [hn,hk]
    decide
  have hcen : D ≤ center G := by
    rw [← centralizer_univ,← coe_top,le_centralizer_iff,← he.sup_eq_top]
    exact sup_le (le_centralizer_iff.mp hc)
      (S.le_centralizer.trans (centralizer_le (show (D : Set G) ⊆ S from map_subtype_le _)))
  have hx3 := factor_at (G := G) (p := 3) (a := 2) (by decide) (by decide)
    (by rw [hn]; decide) (by rw [hn]; decide)
  let R : Sylow 3 G := Sylow.ofCard D (by rw [hd,← hx3.2.2]; rfl)
  have : R.1.Normal := normal_of_le_center hcen
  have hd' : Nat.card D ∣ classes G := central_dvd (by decide : Nat.Prime 3) R hcen
  rw [hk,hd] at hd'
  exact (by decide : ¬9 ∣ 37331) hd'

end Kourovka2052.Phase2
