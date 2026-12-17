module

public import Kourovka2052.PrimeIndex

@[expose] public section

/-! Detect a moving abelian normal section by the index of its centralizer.
The actor is lifted from the quotient. Its order in the group is unrestricted. -/

namespace Kourovka2052.Phase2
open Subgroup

variable {G : Type*} [Group G] [Finite G]

lemma fixed_abelian (N : Subgroup G) [N.Normal] [IsMulCommutative N] (a : G) :
    fixed N a = innerCent N a := by
  have he := classes_comm N
  have hb := ConjClasses.mk_surjective.bijective_of_nat_card_le he.ge
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective ConjClasses.mk hb) ?_)
  intro x
  change x.val ∈ centralizer ({a} : Set G) ↔
    ConjClasses.mk (MulAut.conjNormal a x) = ConjClasses.mk x
  rw [mem_centralizer_singleton_iff,Commute,SemiconjBy,hb.1.eq_iff,Subtype.ext_iff,MulAut.conjNormal_apply,
    mul_inv_eq_iff_eq_mul,eq_comm]

lemma move_mod (N : Subgroup G) [N.Normal] {a : G} {r : ℕ} (hr : Nat.Prime r)
    (ha : a^r ∈ centralizer (N : Set G)) :
    Nat.card N ≡ innerCent N a [MOD r] := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let f : Function.End N := fun x => MulAut.conjNormal a x
  have iter (i : ℕ) (x : N) : ((f^i) x).val = a^i * x.val * (a^i)⁻¹ := by
    induction i with
    | zero => simp; rfl
    | succ i ih =>
      rw [pow_succ' f]
      change a*((f^i) x).val*a⁻¹ = _
      rw [ih,pow_succ' a]
      group
  have hf : f ^ r ^ 1 = 1 := by
    rw [pow_one]
    funext x
    exact Subtype.ext ((iter r x).trans (mul_inv_eq_iff_eq_mul.mpr (ha x.val x.property).symm))
  let _ := Fintype.ofFinite N
  have h := Equiv.Perm.card_fixedPoints_modEq (p := r) (n := 1) hf
  have he : Nat.card (Function.fixedPoints f) = innerCent N a := by
    refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro x
    change MulAut.conjNormal a x = x ↔ x.val ∈ centralizer ({a} : Set G)
    rw [Subtype.ext_iff,MulAut.conjNormal_apply,mul_inv_eq_iff_eq_mul,
      mem_centralizer_singleton_iff,Commute,SemiconjBy,eq_comm]
  rwa [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,he] at h

omit [Finite G] in
lemma rel_card (L D : Subgroup G) :
    Nat.card D = L.relIndex D * Nat.card (D ⊓ L : Subgroup G) := by
  have eq := (L.subgroupOf D).index_mul_card
  rw [← card_subtype D,subgroupOf_map_subtype,inf_comm] at eq
  exact eq.symm

omit [Finite G] in
lemma orbit_index (N : Subgroup G) [N.Normal] (a : G) :
    let L := N ⊔ zpowers a
    let b : L := ⟨a,show a ∈ N ⊔ zpowers a from mem_sup_right (mem_zpowers a)⟩
    (centralizer ({a} : Set G)).relIndex N * cent b = Nat.card L := by
  intro L b
  let D := centralizer ({a} : Set G)
  let E := D ⊓ L
  have hn : N ≤ L := le_sup_left
  have he : E ⊔ N = L := by
    refine le_antisymm (sup_le inf_le_right hn) (sup_le le_sup_right ?_)
    exact zpowers_le.mpr (mem_sup_left (show a ∈ E from
      ⟨mem_centralizer_singleton_iff.mpr rfl,b.property⟩))
  have ht : N.relIndex E = N.relIndex L := by
    calc
      _ = N.relIndex (E ⊔ N) := (relIndex_sup_right E N).symm
      _ = _ := by rw [he]
  have h₁ : cent b = Nat.card E := by
    have hh : D.subgroupOf L = centralizer ({b} : Set L) := by
      ext y
      change y.val ∈ centralizer ({b.val} : Set G) ↔ _
      simp only [mem_centralizer_singleton_iff, Commute, SemiconjBy]; rw [Subtype.ext_iff]; rfl
    rw [cent,← hh,← card_subtype L,subgroupOf_map_subtype]
  have h₂ := rel_card N E
  have h₃ := rel_card N L
  have h₄ := rel_card D N
  rw [ht,show E ⊓ N = D ⊓ N by rw [show E = D ⊓ L from rfl,inf_assoc,inf_eq_right.mpr hn]] at h₂
  rw [inf_eq_right.mpr hn] at h₃
  rw [inf_comm] at h₄
  change D.relIndex N * cent b = Nat.card L
  rw [h₁,h₂,h₃,h₄]
  ring

lemma exact_section (M : Subgroup G) [M.Normal] [IsMulCommutative M]
    {b : G} (hb : b ∉ M) {r t : ℕ} (hr : Nat.Prime r) (hi : M.index = r)
    (ht : t * cent b = Nat.card G) :
    classes G*r^2*t = Nat.card G*(t+r^2-1) := by
  have he := prime_formula M hr hi hb
  rw [classes_comm M,fixed_abelian] at he
  have hc := M.index_mul_card
  rw [hi] at hc
  have hcb : ¬ centralizer ({b} : Set G) ≤ M :=
    fun h => hb (h (mem_centralizer_singleton_iff.mpr rfl))
  rw [inner_rel M b,prime_rel M hr hi hcb] at ht
  have hpos := hr.one_lt
  rw [Nat.add_sub_assoc (by nlinarith : 1 ≤ r^2)]
  calc
    _ = r*t*(r*classes G) := by ring
    _ = r*Nat.card M*t + (t*(r*innerCent M b))*(r^2-1) := by rw [he]; ring
    _ = _ := by rw [hc,ht]; ring

lemma arrow_of_action {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : IsPGroup p N)
    (hd : r ∣ (centralizer (N : Set G)).index) :
    Arrow (Nat.card G) (classes G) r p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  let C := centralizer (N : Set G)
  let π := QuotientGroup.mk' C
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ C) r hd
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective C y
  change orderOf (π a) = r at hy
  have ha : a ∉ C := by
    intro h
    have he : π a = 1 := (QuotientGroup.eq_one_iff a).mpr h
    rw [he,orderOf_one] at hy
    exact hr.one_lt.ne hy
  have har : a^r ∈ C := by
    rw [← QuotientGroup.ker_mk' C,MonoidHom.mem_ker,map_pow,← hy]
    exact pow_orderOf_eq_one _
  let L := N ⊔ zpowers a
  let b : L := ⟨a,mem_sup_right (mem_zpowers a)⟩
  let M := C.subgroupOf L
  have hn : N ≤ C := N.le_centralizer
  have hi : M.index = r := by
    change C.relIndex (N ⊔ zpowers a) = _
    rw [← relIndex_sup_left,← sup_assoc,sup_eq_left.mpr hn,relIndex_sup_left,
      ← QuotientGroup.ker_mk' C,relIndex_ker,MonoidHom.map_zpowers,Nat.card_zpowers]
    exact hy
  have hab : IsMulCommutative M := by
    apply isMulCommutative_iff.mpr
    intro x z
    obtain ⟨u,hu,v,hv,hx⟩ := mem_sup_of_normal_left.mp (show x.val.val ∈ N ⊔ zpowers a from x.val.2)
    obtain ⟨w,hw,s,hs,hz⟩ := mem_sup_of_normal_left.mp (show z.val.val ∈ N ⊔ zpowers a from z.val.2)
    have hvc : v ∈ C := by
      have hh : u*v ∈ C := hx.symm ▸ (show x.val.val ∈ C from x.2)
      exact (C.mul_mem_cancel_left (hn hu)).mp hh
    have he := (show z.val.val ∈ centralizer (N : Set G) from z.2) u hu
    have hvs : v*s = s*v := congrArg Subtype.val
      (mul_comm' (⟨v,hv⟩ : zpowers a) ⟨s,hs⟩)
    apply Subtype.ext
    apply Subtype.ext
    change x.val.val*z.val.val = z.val.val*x.val.val
    have hvz : v*z.val.val = z.val.val*v := by
      rw [← hz,← mul_assoc,← hvc w hw,mul_assoc,hvs,← mul_assoc]
    rw [← hx,mul_assoc,hvz,← mul_assoc,he,mul_assoc]
  let D := centralizer ({a} : Set G)
  let t := D.relIndex N
  have hmul : t * innerCent N a = Nat.card N := (D.subgroupOf N).index_mul_card
  have ht : 1 < t := one_lt_index_of_ne_top (fun he => ha fun x hx =>
    mem_centralizer_singleton_iff.mp
      (show (⟨x,hx⟩ : N) ∈ D.subgroupOf N from he.symm ▸ mem_top _))
  obtain ⟨e,hpow⟩ := IsPGroup.iff_card.mp hN
  have hd' : t ∣ Nat.card N := relIndex_dvd_card D N
  obtain ⟨d,_,hdv⟩ := (Nat.dvd_prime_pow hp).mp (hd'.trans (dvd_of_eq hpow))
  have hcop : ¬r ∣ innerCent N a := by
    intro hh
    exact hne (Nat.prime_eq_prime_of_dvd_pow hr hp
      (hh.trans ((D.subgroupOf N).card_subgroup_dvd_card.trans (dvd_of_eq hpow)))).symm
  have hm := move_mod N hr har
  have hrt : r ∣ t-1 := by
    have hle : innerCent N a ≤ Nat.card N := Nat.le_of_dvd Nat.card_pos (dvd_of_mul_left_eq _ hmul)
    have h := (Nat.modEq_iff_dvd' hle).mp hm.symm
    rw [← hmul,show t * innerCent N a - innerCent N a = (t-1)*innerCent N a by rw [Nat.sub_mul,one_mul]] at h
    exact (hr.dvd_mul.mp h).resolve_right hcop
  have he := exact_section M (b := b) ha hr hi (t := t) (orbit_index N a)
  refine ⟨hr,hd.trans C.index_dvd_card,hp,d,?_,hdv ▸ hd'.trans N.card_subgroup_dvd_card,
    hdv ▸ hrt,?_⟩
  · by_contra! hh
    rw [hdv,show d = 0 by omega,pow_zero] at ht
    omega
  rw [← hdv,← L.index_mul_card,mul_assoc L.index]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (subgroup_mono L))).trans_eq (by
    rw [mul_assoc L.index,mul_assoc L.index,he])

end Kourovka2052.Phase2
