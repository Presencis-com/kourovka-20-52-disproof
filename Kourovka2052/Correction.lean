module

public import Kourovka2052.LinearActions

@[expose] public section

/-! Right corrections in a coset. Products in the abelian kernel express
the sum of the inverse iterates of the first correction. -/

namespace Kourovka2052.Phase2
open Subgroup
open scoped IsMulCommutative

variable {H : Type*} [Group H] (N : Subgroup H) [N.Normal] [IsMulCommutative N]

def correction (a : H) (c : N) (s : ℕ) : N :=
  ∏ j ∈ Finset.range s, MulAut.conjNormal (a⁻¹^j) c

lemma correction_succ (a : H) (c : N) (s : ℕ) :
    correction N a c (s+1) = MulAut.conjNormal a⁻¹ (correction N a c s) * c := by
  unfold correction
  rw [Finset.prod_range_succ',map_prod,pow_zero,map_one,MulAut.one_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [pow_succ',map_mul]
  rfl

lemma correction_expansion (a b : H) (c : N) (hc : b*a*b⁻¹ = a*c.val) (s : ℕ) :
    b*a^s*b⁻¹ = a^s * (correction N a c s).val := by
  induction s with
  | zero => simp [correction]
  | succ s ih =>
    rw [pow_succ,show b*(a^s*a)*b⁻¹ = b*a^s*b⁻¹*(b*a*b⁻¹) by group,ih,hc,
      correction_succ,coe_mul,MulAut.conjNormal_apply,inv_inv]
    group

theorem correction_fixed (a : H) (c : N) (s : ℕ) (hs : 3 ∣ s)
    (ha : a^3 ∈ centralizer (N : Set H)) :
    MulAut.conjNormal a (correction N a c s) = correction N a c s := by
  have h : a^s ∈ centralizer (N : Set H) := by
    obtain ⟨k,rfl⟩ := hs
    rw [pow_mul]
    exact pow_mem ha k
  have he : MulAut.conjNormal (a⁻¹^s) c = c := by
    apply Subtype.ext
    rw [MulAut.conjNormal_apply,inv_pow,mul_inv_eq_iff_eq_mul]
    exact ((show (a^s)⁻¹ ∈ centralizer (N : Set H) from inv_mem h) c.val c.2).symm
  have hr := correction_succ N a c s
  rw [show correction N a c (s+1) = correction N a c s * c by
    unfold correction; rw [Finset.prod_range_succ,he]] at hr
  have hinv := mul_right_cancel hr
  apply (MulAut.conjNormal (H := N) a⁻¹).injective
  rw [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply]
  exact hinv

end Kourovka2052.Phase2
