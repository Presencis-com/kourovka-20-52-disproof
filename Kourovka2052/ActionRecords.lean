module

public import Kourovka2052.NormalSylow
public import Kourovka2052.CommutingLifts
public import Kourovka2052.ClassSieveCert

@[expose] public section

/-! Link the class formulas and subgroup diamond to the numerical checker. -/

namespace Kourovka2052.Phase2
open Subgroup
open scoped IsMulCommutative

def realized (n k : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ Group.IsSolvable G ∧ Odd n ∧
    Nat.card G = n ∧ classes G = k

variable {G : Type} [Group G] [Finite G]

lemma realized_sub [Group.IsSolvable G] (ho : Odd (Nat.card G)) (N : Subgroup G) :
    realized (Nat.card G / N.index) (classes N) := by
  have he : Nat.card G / N.index = Nat.card N :=
    Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero N.index_ne_zero_of_finite) N.card_mul_index.symm
  rw [he]
  exact ⟨N,inferInstance,inferInstance,inferInstance,Odd.of_dvd_nat ho N.card_subgroup_dvd_card,
    rfl,rfl⟩

lemma realized_prime {n k} (h : realized n k) (hn : 1 < n) :
    ∃ r v, Nat.Prime r ∧ r ∣ n ∧ realized (n/r) v ∧ indexOK n k r v = true := by
  obtain ⟨X,i,f,s,o,rfl,rfl⟩ := h
  obtain ⟨N,hN,hp⟩ := prime_subgroup _ X rfl hn
  have : Fact (Nat.Prime N.index) := ⟨hp⟩
  have : IsMulCommutative (X ⧸ N) := (isCyclic_of_prime_card (p := N.index)
    (show Nat.card (X ⧸ N) = N.index from rfl)).isMulCommutative
  exact ⟨_,_,hp,N.index_dvd_card,realized_sub o N,abelian_indexOK N o⟩

lemma realized_direct {n k} {x : Factor} (h : realized n k) (hx : x.Real n)
    (hout : NoOut n k x.p) (hin : NoIn n k x.p) :
    ∃ a b, realized x.q a ∧ realized (n/x.q) b ∧ k = a*b ∧ (x.a ≤ 2 → a = x.q) := by
  obtain ⟨X,i,f,s,o,rfl,rfl⟩ := h
  let P : Sylow x.p X := default
  obtain ⟨H,he,_,hc⟩ := isolated_split hx.1 P hout hin
  have hp := sylowSize hx P
  refine ⟨classes P,classes H,?_,?_,hc,fun ha => ?_⟩
  · exact ⟨P,inferInstance,inferInstance,inferInstance,Odd.of_dvd_nat o hx.dvd,hp,rfl⟩
  · rw [← hp,← he.index_eq_card]
    exact realized_sub o H
  have := smallAbelian hx P ha
  exact (classes_comm P).trans hp

def both (N : Subgroup G) (z : Pairs G) : Prop := z.val.1 ∈ N ∧ z.val.2 ∈ N

open scoped Classical in
noncomputable def mark (N : Subgroup G) (z : Pairs G) : ℕ := if both N z then 1 else 0

lemma mark_sum [Fintype (Pairs G)] (N : Subgroup G) :
    (∑ z, mark N z) = (Nat.card G / N.index)*classes N := by
  classical
  have e : {z : Pairs G // both N z} ≃ Pairs N :=
    ⟨fun z => ⟨(⟨z.val.val.1,z.2.1⟩,⟨z.val.val.2,z.2.2⟩),Subtype.ext z.val.property⟩,
     fun z => ⟨⟨(z.val.1.val,z.val.2.val),congrArg Subtype.val z.2⟩,z.val.1.2,z.val.2.2⟩,
     fun _ => rfl,fun _ => rfl⟩
  unfold mark
  rw [indicator_card,Nat.card_congr e,
    show Nat.card (Pairs N) = classes N * Nat.card N from card_comm_eq_card_conjClasses_mul_card N,
    Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero N.index_ne_zero_of_finite) N.card_mul_index.symm,
    mul_comm]

def AbelianKernel (N : Subgroup G) : Prop := N.Normal ∧ _root_.commutator G ≤ N

lemma abelian_kernel_index (ho : Odd (Nat.card G)) {N : Subgroup G} (h : AbelianKernel N) :
    indexOK (Nat.card G) (classes G) N.index (classes N) = true := by
  have := h.1
  have := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr h.2
  exact abelian_indexOK N ho

lemma nested_index (ho : Odd (Nat.card G)) {N A : Subgroup G} (h : AbelianKernel N)
    (hle : N ≤ A) :
    indexOK (Nat.card G/A.index) (classes A) (N.index/A.index) (classes N) = true := by
  have := h.1
  have hh : AbelianKernel (N.subgroupOf A) := by
    refine ⟨inferInstance,map_le_iff_le_comap.mp ?_⟩
    rw [A.map_subtype_commutator]
    exact (commutator_mono le_top le_top).trans h.2
  have hd := abelian_kernel_index (Odd.of_dvd_nat ho A.card_subgroup_dvd_card) hh
  have hv := classes_equiv (subgroupOfEquivOfLe hle)
  have hi := Nat.pos_of_ne_zero A.index_ne_zero_of_finite
  rw [Nat.div_eq_of_eq_mul_left hi A.card_mul_index.symm,
    Nat.div_eq_of_eq_mul_left hi (relIndex_mul_index hle).symm,← hv]
  exact hd

inductive Evidence (h : ℕ) : Record → Prop
  | cyclic (H : Type) [Group H] [Finite H] [Group.IsSolvable H] (N : Subgroup H)
      (ho : Odd (Nat.card H)) (hh : Nat.card H = h) (hn : AbelianKernel N) :
      Evidence h (.cyclic N.index (classes H) (classes N))
  | split (H : Type) [Group H] [Finite H] [Group.IsSolvable H] (A B : Subgroup H)
      [A.Normal] [B.Normal] [IsCyclic (H ⧸ A)] [IsCyclic (H ⧸ B)]
      (ho : Odd (Nat.card H)) (hh : Nat.card H = h) :
      Evidence h (.split A.index B.index (A ⊓ B : Subgroup H).index
        (classes H) (classes A) (classes B) (classes (A ⊓ B : Subgroup H)))

def actualTrace (n k p : ℕ) (z : Record) :=
  ∃ x : Factor, x.Real n ∧ x.p = p ∧ k = z.value p x.q ∧ Evidence (n/x.q) z

variable {P H : Type} [CommGroup P] [Finite P] [Group H] [Finite H]

def FreeShape (φ : H →* MulAut P) (N : Subgroup H) :=
  AbelianKernel N ∧ N.index ∣ Nat.card P - 1 ∧
    ∀ z : Pairs H, Nat.card (Common φ z.val.1 z.val.2) = 1+(Nat.card P-1)*mark N z

def LineShape (φ : H →* MulAut P) (p : ℕ) (A B : Subgroup H) :=
  A.index ≤ B.index ∧ A.index ∣ p-1 ∧ B.index ∣ p-1 ∧
    (A ⊓ B : Subgroup H).index ∣ A.index*B.index ∧
    ∀ z : Pairs H, Nat.card (Common φ z.val.1 z.val.2) =
      1+(p-1)*mark A z+(p-1)*mark B z+(p-1)^2*mark (A ⊓ B) z

def Classified (φ : H →* MulAut P) (p : ℕ) :=
  (IsCyclic (H ⧸ φ.ker) ∧ FreeShape φ φ.ker) ∨
    (Nat.card P = p^2 ∧ ∃ (A B : Subgroup H) (_ : A.Normal) (_ : B.Normal),
      IsCyclic (H ⧸ A) ∧ IsCyclic (H ⧸ B) ∧ LineShape φ p A B)

omit [Finite H] in
lemma sum_units [Fintype (Pairs H)] :
    (∑ _ : Pairs H, (1 : ℕ)) = Nat.card H * classes H := by
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,← Nat.card_eq_fintype_card,
    show Nat.card (Pairs H) = classes H * Nat.card H from card_comm_eq_card_conjClasses_mul_card H,
    mul_comm]

theorem record_of_shape [Group.IsSolvable H] {φ : H →* MulAut P} {p : ℕ}
    (ho : Odd (Nat.card H)) (hc : Nat.Coprime (Nat.card P) (Nat.card H))
    (hs : Classified φ p) :
    ∃ z, Extension realized p (Nat.card P) (Nat.card H) z ∧
      classes (P ⋊[φ] H) = z.value p (Nat.card P) ∧ Evidence (Nat.card H) z := by
  classical
  let _ := Fintype.ofFinite (Pairs H)
  have hu : realized (Nat.card H) (classes H) :=
    ⟨H,inferInstance,inferInstance,inferInstance,ho,rfl,rfl⟩
  have ht := commuting_lifts φ hc
  rcases hs with ⟨_,hn,hd,hf⟩ | ⟨hp,A,B,hA,hB,ca,cb,hi,di,dj,dm,hs⟩
  · let N := φ.ker
    refine ⟨_,Extension.cyclic ⟨N.index_dvd_card,hd⟩ hu (realized_sub ho N)
      (abelian_kernel_index ho hn),?_,Evidence.cyclic H N ho rfl hn⟩
    rw [Finset.sum_congr rfl (fun z _ => hf z),Finset.sum_add_distrib,sum_units,
      ← Finset.mul_sum,mark_sum] at ht
    exact free_formula Nat.card_pos N.index_dvd_card hd ht
  let N := A ⊓ B
  have ka : AbelianKernel A :=
    ⟨hA,Subgroup.Normal.quotient_commutative_iff_commutator_le.mp ca.isMulCommutative⟩
  have kb : AbelianKernel B :=
    ⟨hB,Subgroup.Normal.quotient_commutative_iff_commutator_le.mp cb.isMulCommutative⟩
  have kn : AbelianKernel N := ⟨inferInstance,le_inf ka.2 kb.2⟩
  refine ⟨_,Extension.split hp ⟨A.index_dvd_card,di⟩ ⟨B.index_dvd_card,dj⟩ hi
    ⟨N.index_dvd_card,index_dvd_of_le inf_le_left,index_dvd_of_le inf_le_right,dm⟩
    hu (realized_sub ho A) (realized_sub ho B) (realized_sub ho N)
    (abelian_kernel_index ho ka) (abelian_kernel_index ho kb) (abelian_kernel_index ho kn)
    (nested_index ho kn inf_le_left) (nested_index ho kn inf_le_right),
    ?_,Evidence.split H A B ho rfl⟩
  rw [Finset.sum_congr rfl (fun z _ => hs z)] at ht
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,mark_sum,sum_units] at ht
  exact split_formula Nat.card_pos A.index_dvd_card B.index_dvd_card N.index_dvd_card di dj dm ht

def ImageTheorem :=
  ∀ (P H : Type) [CommGroup P] [Finite P] [Group H] [Finite H] [Group.IsSolvable H]
    (φ : H →* MulAut P) (p : ℕ), Nat.Prime p → (Nat.card P = p ∨ Nat.card P = p^2) →
      Odd (Nat.card H) → Nat.Coprime (Nat.card P) (Nat.card H) → Classified φ p

theorem realized_laws (image : ImageTheorem) : Laws realized actualTrace where
  size := by
    rintro _ _ ⟨X,i,f,s,o,rfl,rfl⟩
    exact ⟨Nat.card_pos,classes_le X⟩
  cap := by
    rintro _ _ r ⟨X,i,f,s,o,rfl,rfl⟩ hr
    by_cases hab : IsMulCommutative X
    · exact Or.inl (classes_comm X)
    right
    by_cases hz : r = 0
    · rw [hz]; simp
    rw [mul_comm (classes X)]
    exact center_cap hr (by omega) hab
  prime := realized_prime
  direct := realized_direct
  action := by
    rintro _ _ x ⟨X,i,f,s,o,rfl,rfl⟩ hx hq ha
    have : Fact x.p.Prime := ⟨hx.1⟩
    let P : Sylow x.p X := default
    have : P.1.Normal := no_out_normal _ X rfl x.p hx.1 hq P
    have : IsMulCommutative P := smallAbelian hx P ha
    obtain ⟨H,he,hh⟩ := hall_complement x.p P
    have hp := sylowSize hx P
    have hs : Nat.card P = x.p ∨ Nat.card P = x.p^2 := by
      have := hx.pos Nat.card_pos.ne'
      rw [hp,Factor.q]
      rcases show x.a = 1 ∨ x.a = 2 by omega with h|h
      · exact .inl (by rw [h,pow_one])
      exact .inr (by rw [h])
    have ho := Odd.of_dvd_nat o H.card_subgroup_dvd_card
    have hc : Nat.Coprime (Nat.card P) (Nat.card H) := hh.symm ▸ P.card_coprime_index
    let φ : H →* MulAut P := P.1.normalizerMonoidHom.comp
      (inclusion (show H ≤ normalizer (P.1 : Set X) by rw [P.1.normalizer_eq_top]; exact le_top))
    have hi := image P H φ x.p hx.1 hs ho hc
    obtain ⟨z,hz,hv,hw⟩ := record_of_shape ho hc hi
    have eq : P ⋊[φ] H ≃* X := SemidirectProduct.mulEquivSubgroup he
    have : Finite (P ⋊[φ] H) := Finite.of_equiv X eq.symm.toEquiv
    have hk := (classes_equiv eq).symm.trans hv
    have hh' : Nat.card H = Nat.card X / x.q := by
      rw [← hp,← he.card_mul_card,Nat.mul_div_cancel_left _ Nat.card_pos]
    rw [hp,hh'] at hz
    rw [hp] at hk
    rw [hh'] at hw
    exact ⟨z,hz,hk,x,hx,rfl,hk,hw⟩

end Kourovka2052.Phase2
