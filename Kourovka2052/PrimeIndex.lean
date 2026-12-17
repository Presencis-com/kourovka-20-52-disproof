module

public import Kourovka2052.LinearActions
public import Kourovka2052.PowerMap

@[expose] public section

/-! Prime-index transitions from weighted centralizer sums. -/

namespace Kourovka2052.Phase2

open Subgroup

universe u
variable {G : Type u} [Group G] [Finite G]

theorem prime_subgroup (n : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = n → 1 < n → ∃ N : Subgroup G, N.Normal ∧ Nat.Prime N.index := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G instG finG solvG hn hn'
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hn.symm ▸ hn')
    by_cases hs : IsSimpleGroup G
    · have : IsMulCommutative G :=
        isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr solvG)
      exact ⟨⊥,inferInstance,by rw [index_bot]; exact Group.is_simple_iff_prime_card.mp hs⟩
    have ex : ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ K ≠ ⊤ := by
      by_contra! h
      apply hs
      refine ⟨fun K hk => or_iff_not_imp_left.mpr (h K hk)⟩
    obtain ⟨K,hk,hb,ht⟩ := ex
    obtain ⟨L,hL,hp⟩ := ih _ ((quotient_lt K hb).trans_eq hn) (G ⧸ K) rfl
      (one_lt_index_of_ne_top ht)
    refine ⟨L.comap (QuotientGroup.mk' K),inferInstance,?_⟩
    rwa [index_comap_of_surjective _ (QuotientGroup.mk'_surjective K)]

noncomputable abbrev cent (x : G) := Nat.card (centralizer ({x} : Set G))

omit [Finite G] in
lemma class_mass (x : G) :
    Nat.card (ConjClasses.mk x).carrier * cent x = Nat.card G := by
  have he := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) x)
  rw [Nat.card_prod,ConjAct.orbit_eq_carrier_conjClasses] at he
  have e : (centralizer ({x} : Set G)) ≃ MulAction.stabilizer (ConjAct G) x :=
    Equiv.subtypeEquiv ConjAct.toConjAct.toEquiv fun g => by
      rw [centralizer_eq_comap_stabilizer]
      rfl
  rw [cent,Nat.card_congr e,he]
  exact Nat.card_congr ConjAct.toConjAct.symm.toEquiv

lemma class_weight [Fintype G] [Fintype (ConjClasses G)] (w : ConjClasses G → ℕ) :
    (∑ x : G, w (ConjClasses.mk x) * cent x) = (∑ c, w c) * Nat.card G := by
  classical
  rw [← Fintype.sum_fiberwise ConjClasses.mk,Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨a,rfl⟩ := ConjClasses.mk_surjective c
  let B := {x : G // ConjClasses.mk x = ConjClasses.mk a}
  have hb : Nat.card B = Nat.card (ConjClasses.mk a).carrier :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => ConjClasses.mem_carrier_iff_mk_eq.symm)
  have same (x : B) : cent x.val = cent a := by
    have h := class_mass x.val
    rw [x.property] at h
    have : Nonempty (ConjClasses.mk a).carrier := ⟨⟨a,ConjClasses.mem_carrier_mk⟩⟩
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h.trans (class_mass a).symm)
  calc
    _ = ∑ _ : B, w (ConjClasses.mk a) * cent a :=
      Finset.sum_congr rfl fun x _ => by rw [x.property, same x]
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,hb,
        mul_left_comm,class_mass]

variable (N : Subgroup G)

noncomputable abbrev innerCent (x : G) :=
  Nat.card ((centralizer ({x} : Set G)).subgroupOf N)

omit [Finite G] in
lemma inner_val (x : N) : innerCent N x.val = cent x := by
  have he : (centralizer ({x.val} : Set G)).subgroupOf N = centralizer ({x} : Set N) := by
    ext y
    change y.val ∈ centralizer ({x.val} : Set G) ↔ _
    simp only [mem_centralizer_singleton_iff, Commute, SemiconjBy]; rw [Subtype.ext_iff]; rfl
  rw [innerCent,he]

omit [Finite G] in
lemma inner_rel (x : G) :
    cent x = N.relIndex (centralizer ({x} : Set G)) * innerCent N x := by
  let C := centralizer ({x} : Set G)
  have he : Nat.card (N.subgroupOf C) = Nat.card (C.subgroupOf N) := by
    rw [← card_subtype C,← card_subtype N (C.subgroupOf N),
      subgroupOf_map_subtype,subgroupOf_map_subtype,inf_comm]
  exact (N.subgroupOf C).index_mul_card.symm.trans (congrArg (_ * ·) he)

omit [Finite G] in
lemma cross_sum [Fintype G] [Fintype N] :
    (∑ x : G, innerCent N x) = ∑ y : N, cent y.val := by
  classical
  calc
    _ = ∑ x : G, ∑ y : N, if y.val*x = x*y.val then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [indicator_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_centralizer_singleton_iff)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [indicator_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
        eq_comm.trans mem_centralizer_singleton_iff.symm)

variable [N.Normal]

def classAction (a : G) : Function.End (ConjClasses N) :=
  ConjClasses.map (MulAut.conjNormal (H := N) a).toMonoidHom

noncomputable abbrev fixed (a : G) := Nat.card (Function.fixedPoints (classAction N a))

omit [Finite G] in
lemma fixed_one (a : G) : classAction N a 1 = 1 :=
  congrArg ConjClasses.mk (map_one (MulAut.conjNormal (H := N) a))

lemma fixed_pos (a : G) : 0 < fixed N a := by
  have : Nonempty (Function.fixedPoints (classAction N a)) := ⟨⟨1,fixed_one N a⟩⟩
  exact Nat.card_pos

lemma fixed_le (a : G) : fixed N a ≤ classes N :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

lemma fixed_dvd (a : G) (he : classes N = Nat.card N) : fixed N a ∣ classes N := by
  have hb := ConjClasses.mk_surjective.bijective_of_nat_card_le he.ge
  let C := (centralizer ({a} : Set G)).subgroupOf N
  have eq : Nat.card C = fixed N a := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective ConjClasses.mk hb) ?_)
    intro x
    change x.val ∈ centralizer ({a} : Set G) ↔
      ConjClasses.mk (MulAut.conjNormal a x) = ConjClasses.mk x
    rw [mem_centralizer_singleton_iff,Commute,SemiconjBy,hb.1.eq_iff,Subtype.ext_iff,MulAut.conjNormal_apply,
      mul_inv_eq_iff_eq_mul,eq_comm]
  rw [← eq,he]
  exact C.card_subgroup_dvd_card

lemma fixed_parity (a : G) (odd : Odd (Nat.card N)) :
    classes N ≡ fixed N a [MOD 2] := by
  classical
  let invC : ConjClasses N → ConjClasses N :=
    Quotient.lift (fun x : N => ConjClasses.mk x⁻¹) fun x y h => by
      apply ConjClasses.mk_eq_mk_iff_isConj.mpr
      obtain ⟨g,rfl⟩ := isConj_iff.mp h
      exact isConj_iff.mpr ⟨g,conj_inv.symm⟩
  have hinv (c : ConjClasses N) : invC (invC c) = c := by
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
    exact congrArg ConjClasses.mk (inv_inv x)
  have commute (c : ConjClasses N) : classAction N a (invC c) = invC (classAction N a c) := by
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
    exact congrArg ConjClasses.mk (map_inv (MulAut.conjNormal a) x)
  let f : Function.End (ConjClasses N) := fun c => if classAction N a c = c then c else invC c
  have hf : f ^ 2 ^ 1 = 1 := by
    rw [pow_one,sq]
    funext c
    change f (f c) = c
    by_cases h : classAction N a c = c
    · have he : f c = c := ite_eq_left h
      rw [he,he]
    have hn : classAction N a (invC c) ≠ invC c := by
      rw [commute]
      exact fun he => h ((Function.LeftInverse.injective hinv) he)
    have he : f c = invC c := ite_eq_right h
    rw [he]
    exact (show f (invC c) = invC (invC c) from ite_eq_right hn).trans (hinv c)
  have eq : Function.fixedPoints f = Function.fixedPoints (classAction N a) := by
    ext c
    change f c = c ↔ classAction N a c = c
    refine ⟨fun he => ?_,fun h => ite_eq_left h⟩
    by_contra hn
    have hi : invC c = c := (show f c = invC c from ite_eq_right hn).symm.trans he
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
    have hx := inv_class_odd odd (x := x) (ConjClasses.mk_eq_mk_iff_isConj.mp hi.symm)
    subst x
    exact hn (fixed_one N a)
  let _ := Fintype.ofFinite (ConjClasses N)
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hf
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,eq] at h
  exact h

omit [Finite G] in
lemma fixed_iff (x : N) (a : G) :
    classAction N a (ConjClasses.mk x) = ConjClasses.mk x ↔
      a ∈ N ⊔ centralizer ({x.val} : Set G) := by
  change ConjClasses.mk (MulAut.conjNormal a x) = ConjClasses.mk x ↔ _
  rw [eq_comm,ConjClasses.mk_eq_mk_iff_isConj,isConj_iff,mem_sup_of_normal_left]
  constructor
  · rintro ⟨y,hy⟩
    have he := congrArg Subtype.val hy
    change y.val*x.val*y.val⁻¹ = a*x.val*a⁻¹ at he
    refine ⟨y,y.property,y.val⁻¹*a,mem_centralizer_singleton_iff.mpr ?_,by group⟩
    apply mul_inv_eq_iff_eq_mul.mp
    calc
      _ = y.val⁻¹*(a*x.val*a⁻¹)*y.val := by group
      _ = x.val := by rw [← he]; group
  rintro ⟨y,hy,z,hz,rfl⟩
  refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
  change y*x.val*y⁻¹ = y*z*x.val*(y*z)⁻¹
  rw [mul_assoc y z,mem_centralizer_singleton_iff.mp hz]
  group

omit [Finite G] in
lemma prime_rel {r : ℕ} (hr : Nat.Prime r) (hi : N.index = r) {x : G}
    (hx : ¬ centralizer ({x} : Set G) ≤ N) :
    N.relIndex (centralizer ({x} : Set G)) = r := by
  have hd : N.relIndex (centralizer ({x} : Set G)) ∣ N.index :=
    relIndex_dvd_index_of_normal _ _
  rw [hi] at hd
  exact ((Nat.dvd_prime hr).mp hd).resolve_left (fun h => hx (relIndex_eq_one.mp h))

lemma prime_inner {r : ℕ} (hr : Nat.Prime r) (hi : N.index = r)
    {a : G} (ha : a ∉ N) [Fintype G] [Fintype N] :
    (∑ x : N, cent x.val) =
      Nat.card N * classes N + (r-1) * (fixed N a * Nat.card N) := by
  classical
  let w (c : ConjClasses N) := if classAction N a c = c then 1 else (0 : ℕ)
  have hw : (∑ c : ConjClasses N, w c) = fixed N a := by
    refine (Finset.sum_congr rfl fun c _ => ?_).trans
      (indicator_card (fun c : ConjClasses N => c ∈ Function.fixedPoints (classAction N a)))
    have h' : (c ∈ Function.fixedPoints (classAction N a)) ↔ classAction N a c = c := Iff.rfl
    by_cases h : classAction N a c = c <;> simp only [w, h', h, ↓reduceIte]
  have point (x : N) :
      cent x.val = cent x + (r-1)*(w (ConjClasses.mk x)*cent x) := by
    let C := centralizer ({x.val} : Set G)
    rw [inner_rel N,inner_val]
    by_cases h : C ≤ N
    · have hn : classAction N a (ConjClasses.mk x) ≠ ConjClasses.mk x := by
        rw [Ne,fixed_iff,sup_eq_left.mpr h]
        exact ha
      rw [relIndex_eq_one.mpr h,one_mul,show w (ConjClasses.mk x) = 0 from ite_eq_right hn,
        zero_mul,mul_zero,add_zero]
    have ht : N ⊔ C = ⊤ := by
      apply index_eq_one.mp
      have he := relIndex_mul_index (show N ≤ N ⊔ C from le_sup_left)
      rw [relIndex_sup_left,prime_rel N hr hi h,hi] at he
      exact Nat.eq_of_mul_eq_mul_left hr.pos (he.trans (mul_one r).symm)
    have hf := (fixed_iff N x a).mpr (by rw [ht]; exact mem_top _)
    rw [prime_rel N hr hi h,show w (ConjClasses.mk x) = 1 from ite_eq_left hf,one_mul]
    have := hr.one_lt
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rw [← hw,← class_weight,centralizer_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => point x

theorem prime_formula {r : ℕ} (hr : Nat.Prime r) (hi : N.index = r) {a : G} (ha : a ∉ N) :
    r * classes G = classes N + (r^2-1)*fixed N a := by
  classical
  let _ := Fintype.ofFinite G
  let Y := {x : G // x ∉ N}
  have inner : (∑ x : N, innerCent N x.val) = Nat.card N * classes N := by
    rw [centralizer_sum]
    exact Finset.sum_congr rfl fun x _ => inner_val N x
  have outer : (∑ y : Y, cent y.val) = r * ∑ y : Y, innerCent N y.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [inner_rel N,prime_rel N hr hi (fun h =>
      y.property (h (mem_centralizer_singleton_iff.mpr rfl)))]
  have h₁ := Fintype.sum_subtype_add_sum_subtype (fun x : G => x ∈ N) (innerCent N)
  have h₂ := Fintype.sum_subtype_add_sum_subtype (fun x : G => x ∈ N) cent
  rw [cross_sum N, prime_inner N hr hi ha, inner] at h₁
  rw [← centralizer_sum,prime_inner N hr hi ha,outer] at h₂
  have h₃ := Nat.add_left_cancel h₁
  have hcard := N.index_mul_card
  rw [hi] at hcard
  rw [h₃,← hcard] at h₂
  have hp := hr.one_lt
  have eh : r^2-1 = (r-1)+r*(r-1) := by
    have he : r = (r-1)+1 := by omega
    have hsq : r^2 = (r-1)+r*(r-1)+1 := by nlinarith
    omega
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := N))
  rw [eh]
  nlinarith only [h₂]


lemma quotient_lower [IsMulCommutative (G ⧸ N)] :
    N.index ≤ classes G ∧ classes N + N.index*N.index-1 ≤ N.index * classes G := by
  classical
  constructor
  · change Nat.card (G ⧸ N) ≤ _
    rw [← classes_comm]
    exact Nat.card_le_card_of_surjective _ (ConjClasses.map_surjective
      (QuotientGroup.mk'_surjective N))
  let _ := Fintype.ofFinite G
  let Y := {x : G // x ∉ N}
  have hpos : 0 < N.index := Nat.pos_of_ne_zero N.index_ne_zero_of_finite
  have hs (x : G) : N.index ≤ cent x := by
    have he : Nat.card (ConjClasses.mk x).carrier ≤ Nat.card N := by
      let t : (ConjClasses.mk x).carrier → N := fun y => ⟨x⁻¹*y.val,by
        obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
          (ConjClasses.mem_carrier_iff_mk_eq.mp y.property).symm)
        rw [← QuotientGroup.ker_mk' N,MonoidHom.mem_ker,← hg,map_mul,map_inv,map_mul,
          map_mul,map_inv,mul_comm' ((QuotientGroup.mk' N) g) ((QuotientGroup.mk' N) x),
          mul_assoc _ _ ((QuotientGroup.mk' N g)⁻¹),mul_inv_cancel,mul_one,inv_mul_cancel]⟩
      exact Nat.card_le_card_of_injective t fun _ _ h =>
        Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
    apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := N))
    rw [N.card_mul_index,← class_mass x]
    exact Nat.mul_le_mul_right _ he
  have inside (x : N) :
      cent x + (if x = 1 then 1 else 0)*((N.index-1)*Nat.card N) ≤ cent x.val := by
    by_cases hx : x = 1
    · subst x
      have hN : centralizer ({(1 : N)} : Set N) = ⊤ :=
        centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr (one_mem _))
      have hG : centralizer ({(1 : G)} : Set G) = ⊤ :=
        centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr (one_mem _))
      simp only [cent,Subgroup.coe_one,hN,hG,card_top,↓reduceIte,one_mul]
      rw [← N.index_mul_card]
      nlinarith [Nat.sub_add_cancel hpos]
    rw [ite_eq_right hx,zero_mul,add_zero,← inner_val]
    exact Nat.card_le_card_of_injective
      (fun y : (centralizer ({x.val} : Set G)).subgroupOf N =>
        (⟨y.val.val,y.property⟩ : centralizer ({x.val} : Set G)))
      fun _ _ e => Subtype.ext (Subtype.ext (congrArg (Subtype.val : centralizer ({x.val} : Set G) → G) e))
  have ineq := Finset.sum_le_sum (s := Finset.univ) fun x _ => inside x
  have out := Finset.sum_le_sum (s := Finset.univ) fun y : Y => fun _ => hs y.val
  have he := Fintype.sum_subtype_add_sum_subtype (fun x : G => x ∈ N) cent
  have hy : Nat.card N + Nat.card Y = Nat.card G := by
    have hy' := Fintype.sum_subtype_add_sum_subtype (fun x : G => x ∈ N) (fun _ => (1 : ℕ))
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,← Nat.card_eq_fintype_card]
      using hy'
  have hh : (∑ x : N, cent x) = Nat.card N * classes N := (centralizer_sum N).symm
  rw [Finset.sum_add_distrib,hh,← Finset.sum_mul,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),one_mul] at ineq
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at out
  have all := (Nat.add_le_add ineq out).trans_eq (he.trans (centralizer_sum G).symm)
  have hh' := N.index_mul_card
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := N))
  have h₁ : N.index - 1 + 1 = N.index := Nat.sub_add_cancel hpos
  have h₂ : classes N + N.index*N.index - 1 + 1 = classes N + N.index*N.index :=
    Nat.sub_add_cancel (by have : 0 < classes N := Nat.card_pos; omega)
  nlinarith only [all,congrArg (· * N.index) hy,congrArg (· * N.index) hh',
    congrArg (· * classes G) hh',congrArg (· * Nat.card N) h₁,congrArg (· * Nat.card N) h₂]

lemma prime_period {r u v f : ℕ} (hr : r.Prime) (ho : Odd r)
    (h : r*u = v+(r^2-1)*f) (he : v ≡ f [MOD 2]) (hf : f ≤ v) :
    2*(r*r-1) ∣ r*v-u := by
  have hp := hr.one_lt
  have eq : r^2-1+1 = r^2 := Nat.sub_add_cancel (by nlinarith)
  have hd : r ∣ v-f := by
    have ht : r*u = v-f + r*(r*f) := by
      nlinarith only [h,congrArg (· * f) eq,Nat.sub_add_cancel hf]
    exact (Nat.dvd_add_left (dvd_mul_right r (r*f))).mp (ht ▸ dvd_mul_right r u)
  have hcop : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
    (by have := Nat.odd_iff.mp ho; have := Nat.mod_eq_zero_of_dvd h; omega)
  obtain ⟨t,ht⟩ := hcop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' hf).mp he.symm) hd
  have hv : v = f+2*r*t := by omega
  have e : r*v = u+2*(r*r-1)*t := by
    apply Nat.eq_of_mul_eq_mul_left hr.pos
    rw [← mul_assoc r r]
    simp only [← sq]
    have hs := congrArg (· * f) eq
    have hs' := congrArg (· * (2*r*t)) eq
    nlinarith only [h,hv,hs,hs',congrArg (r^2 * ·) hv]
  exact ⟨t,by rw [e,Nat.add_sub_cancel_left]⟩

theorem abelian_indexOK [IsMulCommutative (G ⧸ N)] (odd : Odd (Nat.card G)) :
    indexOK (Nat.card G) (classes G) N.index (classes N) = true := by
  obtain ⟨hl,hb⟩ := quotient_lower N
  have hu := subgroup_mono N
  unfold indexOK
  split
  next h =>
    have ht := index_eq_one.mp h
    subst N
    exact decide_eq_true (classes_equiv Subgroup.topEquiv.symm)
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hl,hu,hb⟩,?_⟩
  split
  next hr =>
    have hex : ∃ a : G, a ∉ N := by
      by_contra! hh
      exact hr.one_lt.ne ((index_eq_one.mpr (top_le_iff.mp fun x _ => hh x)).symm)
    obtain ⟨a,ha⟩ := hex
    have h := prime_formula N hr rfl ha
    have ho := Odd.of_dvd_nat odd N.card_subgroup_dvd_card
    refine decide_eq_true ⟨prime_period hr (Odd.of_dvd_nat odd N.index_dvd_card) h
      (fixed_parity N a ho) (fixed_le N a),?_⟩
    intro he
    have he' := Nat.eq_of_mul_eq_mul_left hr.pos (he.trans N.index_mul_card.symm)
    have hp := hr.one_lt
    have hf : (N.index*classes G-classes N)/(N.index*N.index-1) = fixed N a := by
      rw [h,sq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt (by nlinarith))]
    rw [hf]
    exact ⟨fixed_pos N a,fixed_dvd N a he'⟩
  rfl

end Kourovka2052.Phase2
