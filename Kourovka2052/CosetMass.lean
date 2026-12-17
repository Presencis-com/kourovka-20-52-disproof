module

public import Kourovka2052.ArrowBound

@[expose] public section

/-! A coset centralizer sum and the cyclic prime-square transition. -/

namespace Kourovka2052.Phase2
open Subgroup

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]

lemma coset_mass [Fintype N] (a : G) :
    (∑ x : N, innerCent N (x.val*a)) = fixed N a * Nat.card N := by
  classical
  let w (c : ConjClasses N) := if classAction N a c = c then 1 else (0 : ℕ)
  have hw : (∑ c, w c) = fixed N a := by
    refine (Finset.sum_congr rfl fun c _ => ?_).trans
      (indicator_card (fun c : ConjClasses N => c ∈ Function.fixedPoints (classAction N a)))
    have h' : (c ∈ Function.fixedPoints (classAction N a)) ↔ classAction N a c = c := Iff.rfl
    by_cases h : classAction N a c = c <;> simp only [w, h', h, ↓reduceIte]
  have row (y : N) :
      Nat.card {x : N // x.val*a ∈ centralizer ({y.val} : Set G)} =
        w (ConjClasses.mk y) * cent y := by
    let C := centralizer ({y.val} : Set G)
    by_cases h : a ∈ N ⊔ C
    · rw [show w (ConjClasses.mk y) = 1 from ite_eq_left ((fixed_iff N y a).mpr h),
        one_mul,← inner_val]
      obtain ⟨b,hb,c,hc,rfl⟩ := mem_sup_of_normal_left.mp h
      refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulRight (⟨b,hb⟩ : N)) ?_)
      intro x
      change x.val*(b*c) ∈ C ↔ x.val*b ∈ C
      rw [← mul_assoc,C.mul_mem_cancel_right hc]
    have hf := mt (fixed_iff N y a).mp h
    rw [show w (ConjClasses.mk y) = 0 from ite_eq_right hf,zero_mul]
    have : IsEmpty {x : N // x.val*a ∈ C} := ⟨fun x => h
      (mem_sup_of_normal_left.mpr ⟨_,N.inv_mem x.val.2,_,x.2,inv_mul_cancel_left _ _⟩)⟩
    exact Nat.card_of_isEmpty
  calc
    _ = ∑ x : N, ∑ y : N, if x.val*a ∈ centralizer ({y.val} : Set G) then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [indicator_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun y =>
        mem_centralizer_singleton_iff.trans (eq_comm.trans mem_centralizer_singleton_iff.symm))
    _ = _ := by
      rw [Finset.sum_comm,← hw,← class_weight]
      exact Finset.sum_congr rfl fun y _ => (indicator_card _).trans (row y)

omit [Finite G] in
lemma fixed_same {a b : G} (h : N ⊔ zpowers a = N ⊔ zpowers b) :
    fixed N a = fixed N b := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro c
  obtain ⟨y,rfl⟩ := ConjClasses.mk_surjective c
  change classAction N a (ConjClasses.mk y) = _ ↔ classAction N b (ConjClasses.mk y) = _
  rw [fixed_iff,fixed_iff,← zpowers_le,← zpowers_le]
  exact ⟨fun ha => le_sup_right.trans (h.ge.trans (sup_le le_sup_left ha)),
    fun hb => le_sup_right.trans (h.le.trans (sup_le le_sup_left hb))⟩

omit [Finite G] in
lemma centralizer_full {a : G} (h : N ⊔ zpowers a = ⊤) :
    cent a = N.index * innerCent N a := by
  have he : N ⊔ centralizer ({a} : Set G) = ⊤ := top_le_iff.mp
    (h.ge.trans (sup_le_sup_left (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl)) _))
  rw [inner_rel N,← relIndex_sup_left,he,relIndex_top_right]

lemma coset_tower (M : Subgroup G) [M.Normal] (hle : N ≤ M) (a : G)
    (h : ∀ x : M, N ⊔ zpowers (x.val*a) = ⊤) :
    fixed M a = N.relIndex M * fixed N a := by
  classical
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite N
  have hgen : N ⊔ zpowers a = ⊤ := by simpa only [coe_one,one_mul] using h 1
  have row (x : M) : innerCent M (x.val*a) = N.relIndex M * innerCent N (x.val*a) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero M.index_ne_zero_of_finite)
    have he : M ⊔ zpowers (x.val*a) = ⊤ :=
      top_le_iff.mp ((h x).ge.trans (sup_le_sup_right hle _))
    rw [← centralizer_full M he,centralizer_full N (h x),← mul_assoc,
      mul_comm M.index,relIndex_mul_index hle]
  have tot : (∑ x : M, innerCent N (x.val*a)) = fixed N a * Nat.card M := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := N))
    calc
      _ = ∑ n : N, ∑ x : M, innerCent N (n.val*(x.val*a)) := by
        have he (n : N) : (∑ x : M, innerCent N (n.val*(x.val*a))) =
            ∑ x : M, innerCent N (x.val*a) :=
          Fintype.sum_equiv (Equiv.mulLeft (inclusion hle n)) _ _ fun x => by
            change innerCent N (n.val*(x.val*a)) = innerCent N (n.val*x.val*a)
            rw [mul_assoc]
        simp_rw [he]
        rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]
      _ = _ := by
        rw [Finset.sum_comm]
        have he (x : M) : (∑ n : N, innerCent N (n.val*(x.val*a))) = fixed N a * Nat.card N :=
          (coset_mass N _).trans (by rw [fixed_same N ((h x).trans hgen.symm)])
        simp only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]
        ring
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := M))
  rw [← coset_mass M,Finset.sum_congr rfl (fun x _ => row x),← Finset.mul_sum,tot,mul_assoc]

lemma gen_of_square {r : ℕ} (hr : r.Prime) (hi : N.index = r^2)
    [IsCyclic (G ⧸ N)] (M : Subgroup G) (hm : M.index = r) (hle : N ≤ M)
    {a : G} (ha : a ∉ M) : N ⊔ zpowers a = ⊤ := by
  classical
  let π := QuotientGroup.mk' N
  have hcard : Nat.card (M.map π) = r := by
    rw [← relIndex_ker,QuotientGroup.ker_mk']
    have he := relIndex_mul_index hle
    rw [hi,hm,sq] at he
    exact Nat.eq_of_mul_eq_mul_right hr.pos he
  have hord : orderOf (π a) = r^2 := by
    have hd : orderOf (π a) ∣ r^2 := by rw [← hi]; exact orderOf_dvd_natCard (π a)
    obtain ⟨d,hd,he⟩ := (Nat.dvd_prime_pow hr).mp hd
    by_cases hh : d = 2
    · exact he.trans (by rw [hh])
    have hp : π a ^ r = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (he ▸ (show r^d ∣ r from (pow_dvd_pow r (show d ≤ 1 by omega)).trans (by rw [pow_one])))
    let S := {x : G ⧸ N | x^r = 1}
    let _ := Fintype.ofFinite (G ⧸ N)
    have hsub : (M.map π : Set (G ⧸ N)) ⊆ S := fun x hx => by
      have hx' := pow_card_eq_one' (x := (⟨x,hx⟩ : M.map π))
      rw [hcard] at hx'
      exact congrArg Subtype.val hx'
    have eq : S = (M.map π : Set (G ⧸ N)) := by
      symm
      apply Set.eq_of_subset_of_ncard_le hsub
      have hm' : (M.map π : Set (G ⧸ N)).ncard = r := hcard
      rw [hm']
      change {x : G ⧸ N | x ^ r = 1}.ncard ≤ r
      rw [Set.ncard_eq_toFinset_card']
      simpa using IsCyclic.card_pow_eq_one_le (α := G ⧸ N) hr.pos
    have hx : a ∈ (M.map π).comap π := show π a ∈ (M.map π : Set (G ⧸ N)) from
      eq ▸ (show π a ∈ S from hp)
    rw [comap_map_eq,QuotientGroup.ker_mk',sup_eq_left.mpr hle] at hx
    exact (ha hx).elim
  apply index_eq_one.mp
  have hh := relIndex_mul_index (show N ≤ N ⊔ zpowers a from le_sup_left)
  have ht : N.relIndex (zpowers a) = r^2 := by
    rw [← QuotientGroup.ker_mk' N,relIndex_ker,MonoidHom.map_zpowers,Nat.card_zpowers]
    exact hord
  rw [relIndex_sup_left,ht,hi] at hh
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hr.pos 2) (hh.trans (mul_one _).symm)

theorem square_transition {r : ℕ} (hr : r.Prime) (hi : N.index = r^2)
    [IsCyclic (G ⧸ N)] (M : Subgroup G) [M.Normal] (hm : M.index = r) (hle : N ≤ M)
    {a : G} (ha : a ∉ M) :
    r*classes G = classes M + (r^2-1)*(r*fixed N a) := by
  have hh := relIndex_mul_index hle
  rw [hm,hi,sq] at hh
  have he := coset_tower N M hle a (fun x => gen_of_square N hr hi M hm hle
    (fun h => ha ((M.mul_mem_cancel_left x.2).mp h)))
  rw [Nat.eq_of_mul_eq_mul_right hr.pos hh] at he
  rw [prime_formula M hr hm ha,he]

lemma fixed_restrict (M : Subgroup G) (hle : N ≤ M) (b : M) :
    fixed (N.subgroupOf M) b = fixed N b.val := by
  let e := subgroupOfEquivOfLe hle
  let f := ConjClasses.map e.toMonoidHom
  have bij : Function.Bijective f :=
    (ConjClasses.map_surjective (f := e.toMonoidHom) e.surjective).bijective_of_nat_card_le
      (classes_equiv e).le
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective f bij) ?_)
  intro c
  obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
  change classAction (N.subgroupOf M) b (ConjClasses.mk x) = ConjClasses.mk x ↔
    f (classAction (N.subgroupOf M) b (ConjClasses.mk x)) = f (ConjClasses.mk x)
  exact bij.1.eq_iff.symm

theorem cyclic_square_formula {r : ℕ} (hr : r.Prime) (hi : N.index = r^2)
    [IsCyclic (G ⧸ N)] (M : Subgroup G) [M.Normal] (hm : M.index = r) (hle : N ≤ M)
    {a : G} (ha : a ∉ M) :
    r^2*classes G = classes N + (r^2-1)*fixed N (a^r) + r^2*(r^2-1)*fixed N a := by
  have hgen := gen_of_square N hr hi M hm hle ha
  have ho : orderOf (QuotientGroup.mk' N a) = r^2 := by
    have he : N.relIndex (zpowers a) = r^2 := by
      rw [← relIndex_sup_left,hgen,relIndex_top_right,hi]
    rw [← QuotientGroup.ker_mk' N,relIndex_ker,MonoidHom.map_zpowers,Nat.card_zpowers] at he
    exact he
  have hmem : a^r ∈ M := by
    rw [← QuotientGroup.ker_mk' M,MonoidHom.mem_ker,map_pow,← hm]
    exact pow_card_eq_one'
  have hout : a^r ∉ N := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one
      ((map_pow (QuotientGroup.mk' N) a r).symm.trans ((QuotientGroup.eq_one_iff _).mpr h))
    rw [ho] at hd
    have := Nat.le_of_dvd hr.pos hd
    nlinarith [hr.one_lt]
  let b : M := ⟨a^r,hmem⟩
  have ht := relIndex_mul_index hle
  rw [hm,hi,sq] at ht
  have h₁ := prime_formula (N.subgroupOf M) hr (Nat.eq_of_mul_eq_mul_right hr.pos ht)
    (a := b) hout
  rw [classes_equiv (subgroupOfEquivOfLe hle),fixed_restrict N M hle] at h₁
  change r * classes M = classes N + (r^2-1)*fixed N (a^r) at h₁
  rw [← h₁,show r^2*classes G = r*(r*classes G) by ring,square_transition N hr hi M hm hle ha]
  ring

lemma fixed_mod {p d : ℕ} (hp : Nat.Prime p) {a : G} (ha : a^(p^d) ∈ N) :
    classes N ≡ fixed N a [MOD p] := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (ConjClasses N)
  have hpw : classAction N a ^ p ^ d = 1 := by
    funext c
    obtain ⟨y,rfl⟩ := ConjClasses.mk_surjective c
    have he (i : ℕ) : (classAction N a ^ i) (ConjClasses.mk y) =
        classAction N (a^i) (ConjClasses.mk y) := by
      induction i with
      | zero =>
        rw [pow_zero,pow_zero]
        exact ((fixed_iff N y 1).mpr (one_mem _)).symm
      | succ i ih =>
        rw [pow_succ' (classAction N a),pow_succ' a]
        change classAction N a ((classAction N a ^ i) (ConjClasses.mk y)) = _
        rw [ih]
        exact congrArg ConjClasses.mk (congrArg (fun f : MulAut N => f y)
          (map_mul (MulAut.conjNormal (H := N)) a (a^i)).symm)
    exact (he _).trans ((fixed_iff N y _).mpr (mem_sup_left ha))
  have hh := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := d) hpw
  have hfp : ∀ (inst : Fintype (Function.fixedPoints (classAction N a))),
      @Fintype.card _ inst = Nat.card (Function.fixedPoints (classAction N a)) :=
    fun inst => (@Nat.card_eq_fintype_card _ inst).symm
  rwa [← Nat.card_eq_fintype_card,hfp] at hh

end Kourovka2052.Phase2
