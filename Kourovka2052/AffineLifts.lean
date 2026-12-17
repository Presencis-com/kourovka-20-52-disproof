module

public import Kourovka2052.ActionRecords

@[expose] public section

/-! Commuting lifts in an arbitrary extension. Outside the action kernel
one coordinate determines the other, even in a nontrivial coset. -/

namespace Kourovka2052.Phase2
open Subgroup

variable {X Y : Type} [Group X] [Group Y] [Finite X] [Finite Y]
  (π : X →* Y) (K : Subgroup Y)

def projectPair (z : Pairs X) : Pairs Y :=
  ⟨(π z.val.1,π z.val.2),z.2.map π⟩

def FreeOutside : Prop :=
  ∀ a : X, π a ∉ K → ∀ x ∈ π.ker, Commute a x → x = 1

omit [Finite Y] in
lemma pair_fiber_bound (hf : FreeOutside π K) (z : Pairs Y) :
    Nat.card {w // projectPair π w = z} ≤
      Nat.card π.ker * (1 + (Nat.card π.ker - 1)*mark K z) := by
  classical
  let F := {w // projectPair π w = z}
  rcases isEmpty_or_nonempty F with h|hne
  · exact (Nat.card_of_isEmpty (α := F)).le.trans (Nat.zero_le _)
  let w := Classical.choice hne
  let a (u : F) := u.val.val.1
  let b (u : F) := u.val.val.2
  have ha (u : F) : π (a u) = z.val.1 := congrArg (fun c : Pairs Y => c.val.1) u.2
  have hb (u : F) : π (b u) = z.val.2 := congrArg (fun c : Pairs Y => c.val.2) u.2
  have hc (u : F) : Commute (a u) (b u) := u.val.2
  have diff_mem {x y : X} (e : π x = π y) : x*y⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
  let A (u : F) : π.ker := ⟨a u*(a w)⁻¹,diff_mem ((ha u).trans (ha w).symm)⟩
  let B (u : F) : π.ker := ⟨b u*(b w)⁻¹,diff_mem ((hb u).trans (hb w).symm)⟩
  have ua {u v : F} (e : A u = A v) : a u = a v := mul_right_cancel (congrArg Subtype.val e)
  have ub {u v : F} (e : B u = B v) : b u = b v := mul_right_cancel (congrArg Subtype.val e)
  have unique {x y t : X} (hx : π x ∉ K) (he : π y = π t)
      (hy : Commute x y) (ht : Commute x t) : y = t :=
    mul_inv_eq_one.mp (hf x hx _ (diff_mem he) (hy.mul_right ht.inv_right))
  have extF {u v : F} (e : a u = a v) (d : b u = b v) : u = v :=
    Subtype.ext (Subtype.ext (Prod.ext e d))
  unfold mark
  split
  next h =>
    have hq : 1 ≤ Nat.card π.ker := Nat.card_pos
    rw [mul_one,show 1+(Nat.card π.ker-1) = Nat.card π.ker by omega,← Nat.card_prod]
    exact Nat.card_le_card_of_injective (fun u : F => (A u,B u)) fun _ _ e =>
      extF (ua (congrArg Prod.fst e)) (ub (congrArg Prod.snd e))
  next hn =>
    rw [mul_zero,add_zero,mul_one]
    by_cases hx : z.val.1 ∈ K
    · have hy : z.val.2 ∉ K := fun h => hn ⟨hx,h⟩
      apply Nat.card_le_card_of_injective B
      intro u v e
      have eq := ub e
      exact extF (unique (x := b u) (by rwa [hb]) ((ha u).trans (ha v).symm)
        (hc u).symm (by rw [eq]; exact (hc v).symm)) eq
    apply Nat.card_le_card_of_injective A
    intro u v e
    have eq := ua e
    exact extF eq (unique (x := a u) (by rwa [ha]) ((hb u).trans (hb v).symm)
      (hc u) (by rw [eq]; exact hc v))

omit [Finite X] [Finite Y] in
lemma extension_card (hs : Function.Surjective π) :
    Nat.card X = Nat.card π.ker * Nat.card Y := by
  rw [← π.ker.card_mul_index,index_ker,MonoidHom.range_eq_top.mpr hs,card_top]

theorem nonsplit_mass (hs : Function.Surjective π) (hf : FreeOutside π K) :
    Nat.card Y * classes X ≤ Nat.card Y * classes Y +
      (Nat.card π.ker-1)*(Nat.card K * classes K) := by
  classical
  let _ := Fintype.ofFinite (Pairs Y)
  have h := Finset.sum_le_sum (s := Finset.univ) fun z _ => pair_fiber_bound π K hf z
  rw [← Nat.card_sigma,Nat.card_congr (Equiv.sigmaFiberEquiv (projectPair π)),
    ← Finset.mul_sum,Finset.sum_add_distrib,sum_units,← Finset.mul_sum,mark_sum,
    Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero K.index_ne_zero_of_finite)
      K.card_mul_index.symm] at h
  rw [show Nat.card (Pairs X) = classes X * Nat.card X from
      card_comm_eq_card_conjClasses_mul_card X,extension_card π hs,mul_comm (classes X),
    mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h Nat.card_pos

theorem nonsplit_product_bound (hs : Function.Surjective π) (hf : FreeOutside π K)
    {r t l : ℕ} (hl : l ≤ K.index)
    (hy : classes Y*r^2*t ≤ Nat.card Y*(t+r^2-1))
    (hk : classes K*r^2*t ≤ Nat.card K*(t+r^2-1)) :
    classes X*r^2*t*l^2*Nat.card π.ker ≤ Nat.card X*(t+r^2-1)*(Nat.card π.ker+l^2-1) := by
  have h := affine_product_bound hy hk K.index_mul_card.symm hl Nat.card_pos
    (nonsplit_mass π K hs hf)
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := Y))
  rw [extension_card π hs]
  exact le_trans (le_of_eq (by ring : Nat.card Y * (classes X*r^2*t*l^2*Nat.card π.ker) =
    Nat.card Y * classes X*r^2*t*l^2*Nat.card π.ker))
    ((Nat.mul_le_mul_right (Nat.card π.ker) h).trans_eq (by ring))

end Kourovka2052.Phase2

namespace Kourovka2052.Phase2
open Subgroup

variable {Y : Type} [Group Y] [Finite Y]

theorem moving_inheritance (K U W : Subgroup Y) [K.Normal] [U.Normal] [W.Normal]
    (t : Y) (hc : Nat.Coprime (orderOf t) K.index)
    (free : ∀ x : U, QuotientGroup.mk' (W.subgroupOf U) (MulAut.conjNormal t x) =
      QuotientGroup.mk' (W.subgroupOf U) x → x ∈ W.subgroupOf U) :
    t ∈ K ∧ ∃ e : ((U ⊓ K : Subgroup Y) ⧸ (W ⊓ K : Subgroup Y).subgroupOf (U ⊓ K)) ≃*
        U ⧸ W.subgroupOf U,
      ∀ x : (U ⊓ K : Subgroup Y), e (QuotientGroup.mk x) =
        QuotientGroup.mk' (W.subgroupOf U) (inclusion inf_le_left x) := by
  have ht : t ∈ K := (QuotientGroup.eq_one_iff _).mp
    (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
      (orderOf_map_dvd (QuotientGroup.mk' K) t) (orderOf_dvd_natCard _)))
  let T := (U ⊓ K : Subgroup Y)
  let Q := W.subgroupOf U
  let π := QuotientGroup.mk' Q
  let A := MulAut.conjNormal (H := U) t
  let σ : (U ⧸ Q) →* U ⧸ Q :=
    QuotientGroup.map Q Q A.toMonoidHom (fun x hx =>
      (inferInstance : W.Normal).conj_mem x.val hx t)
  have fixed_one (z : U ⧸ Q) (hz : σ z = z) : z = 1 := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective Q z
    exact (QuotientGroup.eq_one_iff x).mpr (free x hz)
  let d (z : U ⧸ Q) := σ z*z⁻¹
  have inj : Function.Injective d := by
    intro x y h
    apply inv_mul_eq_one.mp
    apply fixed_one
    change σ x*x⁻¹ = σ y*y⁻¹ at h
    rw [map_mul,map_inv,inv_mul_eq_iff_eq_mul,← mul_assoc,h,inv_mul_cancel_right]
  let φ : T →* U ⧸ Q := π.comp (inclusion inf_le_left)
  have onto : Function.Surjective φ := by
    intro z
    obtain ⟨y,rfl⟩ := Finite.injective_iff_surjective.mp inj z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective Q y
    have hx : (A x*x⁻¹).val ∈ K := by
      change t*x.val*t⁻¹*x.val⁻¹ ∈ K
      rw [mul_assoc t,mul_assoc t]
      exact K.mul_mem ht ((inferInstance : K.Normal).conj_mem _ (K.inv_mem ht) x.val)
    refine ⟨⟨_,(A x*x⁻¹).property,hx⟩,?_⟩
    change π (A x*x⁻¹) = π (A x)*(π x)⁻¹
    rw [map_mul,map_inv]
  have he : (W ⊓ K : Subgroup Y).subgroupOf T = φ.ker := by
    ext x
    change (x.val ∈ W ∧ x.val ∈ K) ↔ (inclusion inf_le_left x) ∈ (QuotientGroup.mk' Q).ker
    rw [QuotientGroup.ker_mk']
    exact and_iff_left x.2.2
  exact ⟨ht,(QuotientGroup.quotientMulEquivOfEq he).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ onto),fun _ => rfl⟩

end Kourovka2052.Phase2
