module

public import Kourovka2052.CoprimeClasses
public import Kourovka2052.Diamond

@[expose] public section

/-! Normal Hall subgroup transitions, including the full order-121 action bound. -/

namespace Kourovka2052.Phase2
open Subgroup

variable {G : Type} [Group G] [Finite G] (N S : Subgroup G) [N.Normal]

abbrev actorKernel := (centralizer (N : Set G)).subgroupOf S

lemma actor_dvd {p d} (hp : p.Prime) (h : Nat.card N = p^d) :
    (actorKernel N S).index ∣ Nat.gcd (Nat.card S) (weight p d) := by
  have : Fact p.Prime := ⟨hp⟩
  have := autoFinite N
  let f := (MulAut.conjNormal (H := N)).comp S.subtype
  have he : f.ker = actorKernel N S := by
    ext a
    change f a = 1 ↔ ∀ x ∈ N, x*a.val = a.val*x
    constructor
    · intro ha x hx
      exact mem_centralizer_singleton_iff.mp ((fixed_equiv_criterion N a.val (⟨x,hx⟩ : N)).mp
        (DFunLike.congr_fun ha _))
    exact fun ha => DFunLike.ext _ _ fun x => (fixed_equiv_criterion N a.val x).mpr
      (mem_centralizer_singleton_iff.mpr (ha x.val x.2))
  rw [← he]
  exact Nat.dvd_gcd f.ker.index_dvd_card (by
    rw [index_ker]; exact f.range.card_subgroup_dvd_card.trans (autoWeight h))

lemma trivial_actor (h : IsComplement' N S) (hi : (actorKernel N S).index = 1) :
    classes G = classes N * classes S := by
  have hs : S ≤ centralizer (N : Set G) := relIndex_eq_one.mp hi
  have : S.Normal := normalizer_eq_top_iff.mp (top_le_iff.mp (h.sup_eq_top.ge.trans
    (sup_le ((le_centralizer_iff.mp hs).trans (centralizer_le_normalizer _)) S.le_normalizer)))
  exact isolated_classes N S h

lemma actor_prime (h : IsComplement' N S) {r} (hr : Nat.Prime r)
    (hi : (actorKernel N S).index = r) (a : S) (ha : a ∉ actorKernel N S) :
    let K := actorKernel N S
    r * classes G = classes N * classes K + (r^2-1)*(fixed N a.val * fixed K a) := by
  intro K
  let q := h.symm.QuotientMulEquiv
  let π := q.toMonoidHom.comp (QuotientGroup.mk' N)
  have hs (s : S) : π s.val = s := q.apply_symm_apply s
  have hn (x : N) : π x.val = 1 := by
    change q ((QuotientGroup.mk' N) x.val) = _
    have hx1 : (QuotientGroup.mk' N) x.val = 1 :=
      MonoidHom.mem_ker.mp (by rw [QuotientGroup.ker_mk']; exact x.2)
    rw [hx1,map_one]
  let M := K.comap π
  have hm : M.index = r := (index_comap_of_surjective K (show Function.Surjective π from
    fun s => ⟨s.val,hs s⟩)).trans hi
  have ham : a.val ∉ M := fun h' => ha (hs a ▸ (show π a.val ∈ K from h'))
  let j : N × K →* M := {
    toFun := fun z => ⟨z.1.val*z.2.val.val,show π _ ∈ K from by
      rw [map_mul,hn,hs,one_mul]; exact z.2.2⟩
    map_one' := Subtype.ext (one_mul _)
    map_mul' := by
      intro x y
      apply Subtype.ext
      change x.1.val*y.1.val*(x.2.val.val*y.2.val.val) =
        x.1.val*x.2.val.val*(y.1.val*y.2.val.val)
      have hc : y.1.val*x.2.val.val = x.2.val.val*y.1.val :=
        (show x.2.val.val ∈ centralizer (N : Set G) from x.2.2) _ y.1.2
      rw [← mul_assoc, mul_assoc _ y.1.val, hc, ← mul_assoc,mul_assoc] }
  have hbij : Function.Bijective j := by
    constructor
    · intro x y he
      have hh : (x.1,x.2.val) = (y.1,y.2.val) := h.1 (congrArg Subtype.val he)
      exact Prod.ext (Prod.mk.inj hh).1 (Subtype.ext (Prod.mk.inj hh).2)
    intro z
    obtain ⟨⟨x,s⟩,he⟩ := h.2 z.val
    change x.val*s.val = z.val at he
    have hz : π z.val ∈ K := z.2
    rw [← he,map_mul,hn,hs,one_mul] at hz
    exact ⟨(x,⟨s,hz⟩),Subtype.ext he⟩
  let e := MulEquiv.ofBijective j hbij
  have he (x : M) : e.symm (MulAut.conjNormal a.val x) =
      (MulAut.conjNormal a.val (e.symm x).1,MulAut.conjNormal a (e.symm x).2) := by
    obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective x
    rw [e.symm_apply_apply,e.symm_apply_eq]
    apply Subtype.ext
    change a.val*(u.val*v.val.val)*a.val⁻¹ =
      a.val*u.val*a.val⁻¹*(a.val*v.val.val*a.val⁻¹)
    group
  rw [prime_formula M hr hm ham,fixed_product N K M a.val a e.symm he,
    classes_equiv e.symm,classes_prod]

theorem full_actor_bound (h : IsComplement' N S) {z : ℕ}
    (hf : ∀ a : S, a ≠ 1 → fixed N a.val ≤ z) :
    Nat.card S * classes G ≤ classes N + (Nat.card S^2-1)*z := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite S
  have hpos : 1 ≤ Nat.card S := Nat.card_pos
  have hs := h.symm.index_eq_card
  let Y := {x : G // x ∉ N}
  have hi : (∑ x : N, innerCent N x.val) = Nat.card N * classes N := by
    rw [centralizer_sum]
    exact Finset.sum_congr rfl fun x _ => inner_val N x
  have hy : (∑ y : Y, cent y.val) ≤ Nat.card S * ∑ y : Y, innerCent N y.val := by
    rw [← hs,Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => restrict_card N _
  have hsum : (∑ x : G, innerCent N x) ≤
      classes N * Nat.card N + (Nat.card S-1)*(z*Nat.card N) := by
    let e : N × S ≃ G := Equiv.ofBijective _ h
    have h1 : fixed N 1 = classes N := by
      refine Nat.card_congr (Equiv.subtypeUnivEquiv ?_)
      intro c
      obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
      exact (fixed_iff N x _).mpr (one_mem _)
    have hb (a : S) : (∑ x : N, innerCent N (x.val*a.val)) ≤
        (if a = 1 then classes N * Nat.card N else z*Nat.card N) := by
      rw [coset_mass]
      split
      next ha => rw [ha,coe_one,h1]
      next ha => exact Nat.mul_le_mul_right _ (hf a ha)
    have ht := Finset.sum_le_sum (s := Finset.univ) fun a _ => hb a
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Finset.sum_comm]
    refine ht.trans_eq ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : S)),ite_eq_left rfl]
    congr 1
    rw [Finset.sum_congr rfl (fun x hx => ite_eq_right (Finset.mem_erase.mp hx).1),
      Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      smul_eq_mul,← Nat.card_eq_fintype_card]
  have ht := Fintype.sum_subtype_add_sum_subtype (fun x : G => x ∈ N) (innerCent N)
  have ht' := Fintype.sum_subtype_add_sum_subtype (fun x : G => x ∈ N) cent
  rw [hi] at ht
  rw [← cross_sum N,← centralizer_sum,← h.card_mul_card] at ht'
  have hdiff : (∑ y : Y, innerCent N y.val) ≤ (Nat.card S-1)*(z*Nat.card N) := by
    rw [mul_comm (classes N)] at hsum
    exact Nat.le_of_add_le_add_left (ht.le.trans hsum)
  have he : Nat.card S^2-1 = (Nat.card S+1)*(Nat.card S-1) := by
    have ee : Nat.card S = Nat.card S-1+1 := by omega
    nlinarith [Nat.sub_add_cancel (by nlinarith : 1 ≤ Nat.card S^2)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := N))
  rw [he]
  nlinarith only [ht',hsum,hy,Nat.mul_le_mul_left (Nat.card S) hdiff]

lemma actor_fixed {p e : ℕ} (hp : Nat.Prime p) (hs : Nat.card S = p^e)
    (hc : ¬p ∣ Nat.card N) (a : S) (ha : a ∉ actorKernel N S) :
    ∃ C : Subgroup N, Nat.card C < Nat.card N ∧ Nat.card N ≡ Nat.card C [MOD p] ∧
      fixed N a.val = classes C := by
  have ht : a.val^(p^e) = 1 := by
    have hh := pow_card_eq_one' (x := a)
    rw [hs] at hh
    exact congrArg Subtype.val hh
  refine ⟨(centralizer ({a.val} : Set G)).subgroupOf N,?_,inner_mod N hp a.val ht,
    coprime_classes N hp a.val ht hc⟩
  rw [← card_top (G := N)]
  apply card_lt_of_lt
  refine lt_top_iff_ne_top.mpr fun h => ha ?_
  intro x hx
  exact mem_centralizer_singleton_iff.mp (show (⟨x,hx⟩ : N) ∈
    (centralizer ({a.val} : Set G)).subgroupOf N from h.symm ▸ mem_top _)

end Kourovka2052.Phase2
