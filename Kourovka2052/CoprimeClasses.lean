module

public import Kourovka2052.CosetMass

@[expose] public section

/-! Coprime class correspondence and the fixed class product formula. -/

namespace Kourovka2052.Phase2
open Subgroup

variable {X : Type*} [Group X] [Finite X]

lemma stable_point {p d : ℕ} (hp : p.Prime) (σ : MulAut X) (hs : σ^(p^d) = 1)
    (S : X → Prop) (hS : ∀ x, S x → S (σ x)) (hc : ¬p ∣ Nat.card {x // S x}) :
    ∃ x, S x ∧ σ x = x := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let f : Function.End {x // S x} := fun x => ⟨σ x.val,hS _ x.2⟩
  have he (x : {x // S x}) (i : ℕ) : ((f^i) x).val = (σ^i) x.val := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ' f,pow_succ' σ]
      exact congrArg σ ih
  have hf : f ^ p ^ d = 1 := by
    funext x
    exact Subtype.ext ((he x _).trans (by rw [hs]; rfl))
  let _ := Fintype.ofFinite {x // S x}
  have hh := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := d) hf
  have hfp : ∀ (inst : Fintype (Function.fixedPoints f)),
      @Fintype.card _ inst = Nat.card (Function.fixedPoints f) :=
    fun inst => (@Nat.card_eq_fintype_card _ inst).symm
  rw [← Nat.card_eq_fintype_card,hfp] at hh
  have hne : Nat.card (Function.fixedPoints f) ≠ 0 :=
    fun e => hc (Nat.modEq_zero_iff_dvd.mp (by rw [e] at hh; exact hh))
  obtain ⟨x,hx⟩ := Classical.choice (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne)).1
  exact ⟨x.val,x.2,congrArg Subtype.val hx⟩

omit [Finite X] in
lemma transporter (x y : X) (h : IsConj x y) :
    Nat.card {g : X // g*x*g⁻¹ = y} = cent x := by
  obtain ⟨a,rfl⟩ := isConj_iff.mp h
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft a) ?_)
  intro g
  change g ∈ centralizer ({x} : Set X) ↔ a*g*x*(a*g)⁻¹ = a*x*a⁻¹
  rw [mem_centralizer_singleton_iff,Commute,SemiconjBy,← mul_inv_eq_iff_eq_mul,
    show a*g*x*(a*g)⁻¹ = a*(g*x*g⁻¹)*a⁻¹ by group,mul_left_inj,mul_right_inj]

variable (N : Subgroup X) [N.Normal]

omit [Finite X] in
lemma fixed_equiv_criterion (a : X) (x : N) :
    MulAut.conjNormal a x = x ↔ x.val ∈ centralizer ({a} : Set X) := by
  rw [Subtype.ext_iff,MulAut.conjNormal_apply,mul_inv_eq_iff_eq_mul,
    mem_centralizer_singleton_iff,Commute,SemiconjBy,eq_comm]

theorem coprime_classes {p d : ℕ} (hp : p.Prime) (a : X)
    (ha : a^(p^d) = 1) (hc : ¬p ∣ Nat.card N) :
    fixed N a = classes ((centralizer ({a} : Set X)).subgroupOf N) := by
  let σ := MulAut.conjNormal (H := N) a
  have hs : σ^(p^d) = 1 := by unfold σ; rw [← map_pow,ha,map_one]
  let C := (centralizer ({a} : Set X)).subgroupOf N
  let f : ConjClasses C → ConjClasses N := ConjClasses.map C.subtype
  have hfix (x : C) : σ x.val = x.val := (fixed_equiv_criterion N a x.val).mpr x.2
  let t : ConjClasses C → Function.fixedPoints (classAction N a) := fun c => ⟨f c,by
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
    exact congrArg ConjClasses.mk (hfix x)⟩
  have hin : Function.Injective t := by
    intro u v huv
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective u
    obtain ⟨y,rfl⟩ := ConjClasses.mk_surjective v
    have h : IsConj x.val y.val := ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val huv)
    obtain ⟨g,hg,hg'⟩ := stable_point hp σ hs (fun g => g*x.val*g⁻¹ = y.val)
      (fun g hg => by simpa only [map_mul,map_inv,hfix] using congrArg σ hg)
      (by rw [transporter _ _ h]; exact fun e =>
        hc (e.trans (card_subgroup_dvd_card _)))
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr
      ⟨⟨g,(fixed_equiv_criterion N a g).mp hg'⟩,Subtype.ext hg⟩)
  have hsur : Function.Surjective t := by
    rintro ⟨c,h⟩
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
    have hd : Nat.card (ConjClasses.mk x).carrier ∣ Nat.card N :=
      ⟨cent x,(class_mass x).symm⟩
    obtain ⟨y,hy,hy'⟩ := stable_point hp σ hs (fun y => y ∈ (ConjClasses.mk x).carrier)
      (fun y hy => ConjClasses.mem_carrier_iff_mk_eq.mpr
        ((congrArg (classAction N a) (ConjClasses.mem_carrier_iff_mk_eq.mp hy)).trans h))
      (fun e => hc (e.trans hd))
    exact ⟨ConjClasses.mk (⟨y,(fixed_equiv_criterion N a y).mp hy'⟩ : C),
      Subtype.ext (ConjClasses.mem_carrier_iff_mk_eq.mp hy)⟩
  exact (Nat.card_congr (Equiv.ofBijective t ⟨hin,hsur⟩)).symm

lemma inner_mod {p d : ℕ} (hp : p.Prime) (a : X) (ha : a^(p^d) = 1) :
    Nat.card N ≡ innerCent N a [MOD p] := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let f : Function.End N := fun x => MulAut.conjNormal a x
  have hf : f ^ p ^ d = 1 := by
    have hi (n : ℕ) (x : N) : (f^n) x = MulAut.conjNormal (a^n) x := by
      induction n with
      | zero => rw [pow_zero f,pow_zero a,map_one]; rfl
      | succ n ih => rw [pow_succ' f,pow_succ' a,map_mul]; exact congrArg f ih
    funext x
    rw [hi,ha,map_one]
    rfl
  let _ := Fintype.ofFinite N
  have hm := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := d) hf
  have hfp : ∀ (inst : Fintype (Function.fixedPoints f)),
      @Fintype.card _ inst = Nat.card (Function.fixedPoints f) :=
    fun inst => (@Nat.card_eq_fintype_card _ inst).symm
  have he : Nat.card (Function.fixedPoints f) = innerCent N a :=
    Nat.card_congr (Equiv.subtypeEquivRight (fixed_equiv_criterion N a))
  rwa [← Nat.card_eq_fintype_card,hfp,he] at hm

variable {S : Type*} [Group S] [Finite S]

omit [Finite X] [Finite S] in
theorem fixed_product (K : Subgroup S) [K.Normal] (M : Subgroup X) [M.Normal]
    (a : X) (b : S) (e : M ≃* N × K)
    (he : ∀ x, e (MulAut.conjNormal a x) =
      (MulAut.conjNormal a (e x).1,MulAut.conjNormal b (e x).2)) :
    fixed M a = fixed N a * fixed K b := by
  let f : ConjClasses M → ConjClasses N × ConjClasses K :=
    fun c => (ConjClasses.map ((MonoidHom.fst N K).comp e.toMonoidHom) c,
      ConjClasses.map ((MonoidHom.snd N K).comp e.toMonoidHom) c)
  have hin : Function.Injective f := by
    intro c d h
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
    obtain ⟨y,rfl⟩ := ConjClasses.mk_surjective d
    have h₁ : IsConj (e x).1 (e y).1 :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Prod.fst h)
    have h₂ : IsConj (e x).2 (e y).2 :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Prod.snd h)
    obtain ⟨g,hg⟩ := isConj_iff.mp h₁
    obtain ⟨k,hk⟩ := isConj_iff.mp h₂
    refine ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨e.symm (g,k),e.injective ?_⟩)
    rw [map_mul,map_mul,map_inv,e.apply_symm_apply]
    exact Prod.ext hg hk
  have hsur : Function.Surjective f := by
    rintro ⟨c,d⟩
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
    obtain ⟨y,rfl⟩ := ConjClasses.mk_surjective d
    refine ⟨ConjClasses.mk (e.symm (x,y)),?_⟩
    exact congrArg (fun z : N × K => (ConjClasses.mk z.1,ConjClasses.mk z.2))
      (e.apply_symm_apply (x,y))
  let U := Function.fixedPoints (classAction N a)
  let V := Function.fixedPoints (classAction K b)
  let T := {z : ConjClasses N × ConjClasses K // classAction N a z.1 = z.1 ∧
    classAction K b z.2 = z.2}
  have equiv : T ≃ U × V :=
    ⟨fun z => (⟨_,z.2.1⟩,⟨_,z.2.2⟩),fun z => ⟨(z.1.val,z.2.val),z.1.2,z.2.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  have H : Function.fixedPoints (classAction M a) ≃ T := by
    apply Equiv.subtypeEquiv (Equiv.ofBijective f ⟨hin,hsur⟩)
    intro c
    change classAction M a c = c ↔ classAction N a (f c).1 = _ ∧ classAction K b (f c).2 = _
    rw [← hin.eq_iff]
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
    change (ConjClasses.mk (e (MulAut.conjNormal a x)).1,ConjClasses.mk (e (MulAut.conjNormal a x)).2)
      = f (ConjClasses.mk x) ↔ _
    rw [he,Prod.ext_iff]
    rfl
  exact (Nat.card_congr (H.trans equiv)).trans (Nat.card_prod _ _)

end Kourovka2052.Phase2
