module

public import Kourovka2052.LinearActions

@[expose] public section

/-! Averaging in multiplicative notation. The norm has the common fixed group
as image and the difference map has the norm kernel as image. -/

namespace Kourovka2052.Phase2

open Subgroup

variable {P H : Type*} [CommGroup P] [Group H] (φ : H →* MulAut P)

def diff (s t : H) : P × P →* P where
  toFun z := (z.1 / φ t z.1) / (z.2 / φ s z.2)
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

abbrev Common (s t : H) := {x : P // φ s x = x ∧ φ t x = x}

def normMap (J : Subgroup H) [Fintype J] : P →* P where
  toFun x := ∏ j : J, φ j.val x
  map_one' := by simp
  map_mul' x y := by simp only [map_mul,Finset.prod_mul_distrib]

lemma norm_left (J : Subgroup H) [Fintype J] (g : J) (x : P) :
    φ g.val (normMap φ J x) = normMap φ J x := by
  change φ g.val (∏ j : J, φ j.val x) = ∏ j : J, φ j.val x
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun j => ?_
  change φ g.val (φ j.val x) = φ (g.val*j.val) x
  rw [map_mul]
  rfl

lemma norm_right (J : Subgroup H) [Fintype J] (g : J) (x : P) :
    normMap φ J (φ g.val x) = normMap φ J x := by
  refine Fintype.prod_equiv (Equiv.mulRight g) _ _ fun j => ?_
  change φ j.val (φ g.val x) = φ (j.val*g.val) x
  rw [map_mul]
  rfl

lemma all_diff (s t : H) {g : H} (hg : g ∈ closure ({s,t} : Set H)) :
    ∀ x : P, x / φ g x ∈ (diff φ s t).range := by
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    intro x
    rcases Set.mem_insert_iff.mp h with rfl|ht
    · exact ⟨(1,x⁻¹),by simp [diff,div_eq_mul_inv,mul_comm]⟩
    obtain rfl := Set.mem_singleton_iff.mp ht
    exact ⟨(x,1),by simp [diff]⟩
  | one => intro x; simp
  | mul a b _ _ ha hb =>
    intro x
    rw [map_mul,MulAut.mul_apply,← div_mul_div_cancel x (φ b x)]
    exact mul_mem (hb x) (ha _)
  | inv a _ ha =>
    intro x
    have h := inv_mem (ha (φ a⁻¹ x))
    rwa [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply,inv_div] at h

lemma all_fixed (s t : H) {x : P} (hx : φ s x = x ∧ φ t x = x)
    {g : H} (hg : g ∈ closure ({s,t} : Set H)) : φ g x = x := by
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    rcases Set.mem_insert_iff.mp h with rfl|ht
    · exact hx.1
    exact (Set.mem_singleton_iff.mp ht).symm ▸ hx.2
  | one => rw [map_one]; rfl
  | mul a b _ _ ha hb => rw [map_mul,MulAut.mul_apply,hb,ha]
  | inv a _ ha =>
    apply (φ a).injective
    rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply,ha]

variable [Finite P] [Finite H]

omit [Finite P] [Finite H] in
lemma undo_power {J : Subgroup H} (hc : Nat.Coprime (Nat.card P) (Nat.card H)) (x : P) :
    ∃ i : ℕ, (x ^ Nat.card J)^i = x :=
  exists_pow_eq_self_of_coprime
    ((hc.symm.coprime_dvd_left J.card_subgroup_dvd_card).coprime_dvd_right (orderOf_dvd_natCard x))

omit [Finite P] [Finite H] in
lemma norm_kernel (hc : Nat.Coprime (Nat.card P) (Nat.card H)) (s t : H)
    (J : Subgroup H) [Fintype J] (hJ : J = closure ({s,t} : Set H)) :
    (diff φ s t).range = (normMap φ J).ker := by
  have hs : s ∈ J := hJ.symm ▸ subset_closure (by simp)
  have ht : t ∈ J := hJ.symm ▸ subset_closure (by simp)
  apply le_antisymm
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    change normMap φ J ((x / φ t x) / (y / φ s y)) = 1
    rw [map_div,map_div,map_div,norm_right φ J ⟨t,ht⟩,norm_right φ J ⟨s,hs⟩,
      div_self',div_self',div_one]
  intro x hx
  have h := (diff φ s t).range.prod_mem (t := Finset.univ)
    (fun j : J => fun _ => all_diff φ s t (g := j.val) (hJ ▸ j.property) x)
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card] at h
  change x ^ Nat.card J / normMap φ J x ∈ _ at h
  rw [MonoidHom.mem_ker.mp hx,div_one] at h
  obtain ⟨i,hi⟩ := undo_power (J := J) hc x
  exact hi ▸ pow_mem h i

omit [Finite P] [Finite H] in
lemma norm_range (hc : Nat.Coprime (Nat.card P) (Nat.card H)) (s t : H)
    (J : Subgroup H) [Fintype J] (hJ : J = closure ({s,t} : Set H)) :
    Nat.card (normMap φ J).range = Nat.card (Common φ s t) := by
  refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
  intro x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨norm_left φ J ⟨s,hJ.symm ▸ subset_closure (by simp)⟩ y,
           norm_left φ J ⟨t,hJ.symm ▸ subset_closure (by simp)⟩ y⟩
  intro hx
  obtain ⟨i,hi⟩ := undo_power (J := J) hc x
  refine ⟨x^i,?_⟩
  have hn : normMap φ J x = x ^ Nat.card J := by
    calc
      _ = ∏ _j : J, x := Finset.prod_congr rfl fun j _ =>
        all_fixed φ s t hx (g := j.val) (hJ ▸ j.property)
      _ = _ := by rw [Finset.prod_const,Finset.card_univ,Nat.card_eq_fintype_card]
  rw [map_pow,hn,hi]

lemma kernel_card {X Y : Type*} [Group X] [Group Y] (f : X →* Y) :
    Nat.card f.range * Nat.card f.ker = Nat.card X := by
  rw [← index_ker,f.ker.index_mul_card]

theorem lift_card (hc : Nat.Coprime (Nat.card P) (Nat.card H)) (s t : H) :
    Nat.card (diff φ s t).ker = Nat.card P * Nat.card (Common φ s t) := by
  classical
  let J := closure ({s,t} : Set H)
  let _ := Fintype.ofFinite J
  have h := kernel_card (normMap φ J)
  rw [norm_range φ hc s t J rfl,← norm_kernel φ hc s t J rfl] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := (diff φ s t).range))
  rw [kernel_card,Nat.card_prod,← mul_assoc,mul_comm (Nat.card (diff φ s t).range),
    mul_assoc,mul_comm (Nat.card (diff φ s t).range),h]

def pairEquiv : Pairs (P ⋊[φ] H) ≃ Σ z : Pairs H, (diff φ z.val.1 z.val.2).ker where
  toFun z := by
    let a := z.val.1
    let b := z.val.2
    have e : a*b = b*a := z.property
    refine ⟨⟨(a.right,b.right),congrArg SemidirectProduct.right e⟩,(a.left,b.left),?_⟩
    change (a.left / φ b.right a.left) / (b.left / φ a.right b.left) = 1
    rw [div_eq_one,div_eq_div_iff_mul_eq_mul]
    exact congrArg SemidirectProduct.left e
  invFun z := by
    rcases z with ⟨⟨⟨s,t⟩,hst⟩,⟨⟨a,b⟩,hab⟩⟩
    change (a / φ t a) / (b / φ s b) = 1 at hab
    rw [div_eq_one,div_eq_div_iff_mul_eq_mul] at hab
    exact ⟨(⟨a,s⟩,⟨b,t⟩),SemidirectProduct.ext hab hst⟩
  left_inv z := rfl
  right_inv z := by rcases z with ⟨⟨⟨_,_⟩,_⟩,⟨⟨_,_⟩,_⟩⟩; rfl

theorem commuting_lifts [Fintype (Pairs H)] (hc : Nat.Coprime (Nat.card P) (Nat.card H)) :
    Nat.card H * classes (P ⋊[φ] H) =
      ∑ z : Pairs H, Nat.card (Common φ z.val.1 z.val.2) := by
  have h := Nat.card_congr (pairEquiv φ)
  rw [Nat.card_sigma] at h
  simp_rw [lift_card φ hc] at h
  rw [← Finset.mul_sum] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P))
  rw [← h]
  unfold Pairs classes
  rw [card_comm_eq_card_conjClasses_mul_card,SemidirectProduct.card]
  ring

end Kourovka2052.Phase2
