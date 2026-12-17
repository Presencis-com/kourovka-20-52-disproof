module

public import Kourovka2052.NormalCases
public import Kourovka2052.AffineLifts

@[expose] public section

/-! Fixed classes over a central layer, without a splitting assumption. -/

namespace Kourovka2052.Phase2
open Subgroup

variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
lemma translated {x y z : X} (h : IsConj x y) (hz : z ∈ center X) :
    IsConj (x*z) (y*z) := by
  obtain ⟨a,rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨a,by rw [← mul_assoc,mul_assoc _ z,← mem_center_iff.mp hz,
    ← mul_assoc]⟩

lemma affine_inj (D : Subgroup X) [D.Normal] (hc : D ≤ center X)
    (σ : MulAut X) (hs : ∀ x ∈ D, σ x ∈ D) (hf : ∀ x ∈ D, σ x = x → x = 1)
    {x y : X} (hx : IsConj x (σ x)) (hy : IsConj y (σ y))
    (hq : IsConj (QuotientGroup.mk' D x) (QuotientGroup.mk' D y)) : IsConj x y := by
  let π := QuotientGroup.mk' D
  obtain ⟨t,ht⟩ := isConj_iff.mp hq
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective D t
  let w := g*x*g⁻¹
  have hw : IsConj x w := isConj_iff.mpr ⟨g,rfl⟩
  let v : D := ⟨w⁻¹*y,by
    rw [← QuotientGroup.ker_mk' D,MonoidHom.mem_ker]
    change π ((g*x*g⁻¹)⁻¹*y) = 1
    rw [map_mul,map_inv,map_mul,map_mul,map_inv,ht,inv_mul_cancel]⟩
  have hy' : w*v.val = y := mul_inv_cancel_left _ _
  let d : D → D := fun z => ⟨σ z.val*z.val⁻¹,D.mul_mem (hs _ z.2) (D.inv_mem z.2)⟩
  have inj : Function.Injective d := by
    intro z z' he
    have e : σ z.val*z.val⁻¹ = σ z'.val*z'.val⁻¹ := congrArg Subtype.val he
    have hh : σ (z.val⁻¹*z'.val) = z.val⁻¹*z'.val := by
      rw [map_mul,map_inv,inv_mul_eq_iff_eq_mul,← mul_assoc,e,inv_mul_cancel_right]
    exact Subtype.ext (inv_mul_eq_one.mp (hf _ (D.mul_mem (D.inv_mem z.2) z'.2) hh))
  let T (z : D) := IsConj x (x*z.val)
  have lift (z : D) (hz : IsConj (x*z.val) (x*(σ z.val))) : T (d z) := by
    have hh := translated hz ((center X).inv_mem (hc z.2))
    rw [mul_inv_cancel_right,mul_assoc] at hh
    exact hh
  have hstable (z : D) (hz : T z) : T (d z) := by
    apply lift
    have hh : IsConj (σ x) (σ (x*z.val)) := σ.toMonoidHom.map_isConj hz
    rw [map_mul] at hh
    exact hz.symm.trans ((hx.trans hh).trans (translated hx.symm (hc (hs _ z.2))))
  have hd : T (d v) := by
    apply lift
    have hv := translated hw (hc v.2)
    rw [hy'] at hv
    have h' : IsConj (σ (x*v.val)) (σ y) := σ.toMonoidHom.map_isConj hv
    rw [map_mul] at h'
    exact (hv.trans hy).trans (h'.symm.trans (translated hx.symm (hc (hs _ v.2))))
  let f : {z // T z} → {z // T z} := fun z => ⟨d z.val,hstable _ z.property⟩
  have hfi : Function.Injective f := fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  obtain ⟨z,hz⟩ := (Finite.injective_iff_surjective.mp hfi) ⟨d v,hd⟩
  have htv : T v := (show z.val = v from inj (congrArg Subtype.val hz)) ▸ z.property
  rw [← hy']
  exact htv.trans (translated hw (hc v.2))

lemma affine_fixed (M : Subgroup X) [M.Normal] (D : Subgroup M) [D.Normal]
    (hc : D ≤ center M) (a : X)
    (hs : ∀ x ∈ D, MulAut.conjNormal (H := M) a x ∈ D)
    (hf : ∀ x ∈ D, MulAut.conjNormal (H := M) a x = x → x = 1) :
    fixed M a ≤ classes (M ⧸ D) := by
  let t : Function.fixedPoints (classAction M a) → ConjClasses (M ⧸ D) :=
    fun c => ConjClasses.map (QuotientGroup.mk' D) c.val
  apply Nat.card_le_card_of_injective t
  rintro ⟨c,hc'⟩ ⟨d,hd⟩ he
  obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
  obtain ⟨y,rfl⟩ := ConjClasses.mk_surjective d
  exact Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr
    (affine_inj D hc _ hs hf (ConjClasses.mk_eq_mk_iff_isConj.mp (Eq.symm hc'))
      (ConjClasses.mk_eq_mk_iff_isConj.mp (Eq.symm hd))
      (ConjClasses.mk_eq_mk_iff_isConj.mp he)))

lemma affine_step (V : Subgroup X) [V.Normal] [IsMulCommutative V]
    {r} (hr : Nat.Prime r) (hi : (centralizer (V : Set X)).index = r)
    (free : ∀ a : X, a ∉ centralizer (V : Set X) → innerCent V a = 1) :
    let M := centralizer (V : Set X)
    let D := V.subgroupOf M
    r * classes X ≤ (Nat.card V + r^2 - 1)*classes (M ⧸ D) := by
  intro M D
  obtain ⟨a,ha⟩ := outside M (hi.symm ▸ hr.one_lt)
  have hc : D ≤ center M := by
    intro x hx
    exact mem_center_iff.mpr fun y => Subtype.ext ((show y.val ∈ centralizer (V : Set X)
      from y.2) x.val hx).symm
  have hd : Nat.card D = Nat.card V := Nat.card_congr (subgroupOfEquivOfLe V.le_centralizer).toEquiv
  have hfix : fixed M a ≤ classes (M ⧸ D) := by
    refine affine_fixed M D hc a (fun x hx => (inferInstance : V.Normal).conj_mem _ hx a) ?_
    intro x hx he
    let C := (centralizer ({a} : Set X)).subgroupOf V
    have hC : Nat.card C = 1 := free a ha
    have : Subsingleton C := (Nat.card_eq_one_iff_unique.mp hC).1
    have hm : x.val ∈ centralizer ({a} : Set X) :=
      (fixed_equiv_criterion M a x).mp he
    have hx' : (⟨⟨x.val,hx⟩,hm⟩ : C) = 1 := Subsingleton.elim _ _
    exact Subtype.ext (congrArg (fun y : C => y.val.val) hx')
  have hq := quotient_mono D
  rw [hd] at hq
  rw [prime_formula M hr hi ha,Nat.add_sub_assoc (by have := hr.one_lt; nlinarith : 1 ≤ r^2),
    add_mul]
  exact Nat.add_le_add hq (Nat.mul_le_mul_left _ hfix)

end Kourovka2052.Phase2
