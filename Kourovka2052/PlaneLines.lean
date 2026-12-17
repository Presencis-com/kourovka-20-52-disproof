module

public import Kourovka2052.PlaneImage
public import Kourovka2052.ActionRecords
public import Kourovka2052.FreeCyclic

@[expose] public section

/-! From commuting automorphisms to a free action or a pair of invariant lines. -/

namespace Kourovka2052.Phase2

open Subgroup

variable {P H : Type} [CommGroup P] [Finite P] [Group H] [Finite H] {p : ℕ}

lemma plane_comm [Group.IsSolvable H] (φ : H →* MulAut P)
    (hp : Nat.Prime p) (hP : Nat.card P = p ∨ Nat.card P = p^2)
    (ho : Odd (Nat.card H)) (hc : Nat.Coprime (Nat.card P) (Nat.card H)) :
    IsMulCommutative φ.range := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hcy : IsCyclic P
  · let e := IsCyclic.mulAutMulEquiv P
    exact isMulCommutative_iff.mpr fun a b => Subtype.ext (e.injective
      (by rw [Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul,mul_comm]))
  have hq := hP.resolve_left (fun he => hcy (isCyclic_of_prime_card he))
  have hx (x : P) : x^p = 1 := by
    obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp ((orderOf_dvd_natCard x).trans (dvd_of_eq hq))
    have hk' : k ≤ 1 := by
      by_contra! hn
      exact hcy (isCyclic_of_orderOf_eq_card x (by rw [he,show k = 2 by omega,hq]))
    exact orderOf_dvd_iff_pow_eq_one.mp (he.symm ▸ (show p^k ∣ p by
      exact (pow_dvd_pow p hk').trans (dvd_of_eq (pow_one p))))
  let V := Additive P
  let : Module (ZMod p) V := AddCommGroup.zmodModule (fun x => by
    have hns : ∀ n : ℕ, (n • x).toMul = x.toMul ^ n := by
      intro n
      induction n with
      | zero => rw [zero_nsmul,pow_zero]; rfl
      | succ n ih => rw [succ_nsmul,pow_succ,← ih]; rfl
    exact Additive.toMul.injective ((hns p).trans (hx x.toMul)))
  have hVcard : Nat.card V = p^2 := (Nat.card_congr (@Additive.toMul P)).trans hq
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by rw [hVcard]; nlinarith [hp.one_lt])
  obtain ⟨e0,he0⟩ := exists_ne (0 : V)
  have hnsurj : ¬∀ y : V, ∃ c : ZMod p, c • e0 = y := by
    intro hs
    have hle := Nat.card_le_card_of_surjective (fun c : ZMod p => c • e0) hs
    rw [hVcard,Nat.card_zmod] at hle
    nlinarith [hp.one_lt]
  push Not at hnsurj
  obtain ⟨e1,he1⟩ := hnsurj
  have hzero (a b : ZMod p) (h : a • e0 + b • e1 = 0) : a = 0 ∧ b = 0 := by
    by_cases hb : b = 0
    · rw [hb,zero_smul,add_zero] at h
      by_cases ha : a = 0
      · exact ⟨ha,hb⟩
      · exfalso
        apply he0
        calc e0 = (1 : ZMod p) • e0 := (one_smul _ _).symm
          _ = (a⁻¹ * a) • e0 := by rw [inv_mul_cancel₀ ha]
          _ = a⁻¹ • (a • e0) := mul_smul _ _ _
          _ = a⁻¹ • 0 := by rw [h]
          _ = 0 := smul_zero _
    · exfalso
      apply he1 (-b⁻¹ * a)
      have hneg : -(a • e0) = b • e1 := by
        rw [← add_zero (-(a • e0)),← h,neg_add_cancel_left]
      calc (-b⁻¹ * a) • e0
          = b⁻¹ • (-(a • e0)) := by rw [neg_mul,neg_smul,mul_smul,smul_neg]
        _ = b⁻¹ • (b • e1) := by rw [hneg]
        _ = e1 := by rw [← mul_smul,inv_mul_cancel₀ hb,one_smul]
  let φv : (Fin 2 → ZMod p) → V := fun c => c 0 • e0 + c 1 • e1
  have hφ_inj : Function.Injective φv := by
    intro c d h
    have hz : (c 0 - d 0) • e0 + (c 1 - d 1) • e1 = 0 := by
      rw [sub_smul,sub_smul]
      have h' : c 0 • e0 + c 1 • e1 - (d 0 • e0 + d 1 • e1) = 0 := sub_eq_zero.mpr h
      rw [← h']; abel
    have ⟨h0,h1⟩ := hzero _ _ hz
    funext i; fin_cases i
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
  have hcard2 : Nat.card (Fin 2 → ZMod p) = p^2 := by
    let eProd : (Fin 2 → ZMod p) ≃ ZMod p × ZMod p :=
      ⟨fun c => (c 0, c 1), fun q => ![q.1, q.2],
       fun c => funext fun i => by fin_cases i <;> rfl, fun _ => rfl⟩
    rw [Nat.card_congr eProd,Nat.card_prod,Nat.card_zmod,sq]
  let eV : (Fin 2 → ZMod p) ≃ V :=
    Equiv.ofBijective φv (hφ_inj.bijective_of_nat_card_le (by rw [hVcard,hcard2]))
  let u : Fin 2 → V := ![e0, e1]
  let F (a : φ.range) : V →+ V :=
    { toFun := fun x => Additive.ofMul (a.val x.toMul)
      map_zero' := congrArg Additive.ofMul (map_one a.val)
      map_add' := fun x y => congrArg Additive.ofMul (map_mul a.val x.toMul y.toMul) }
  have F_smul (a : φ.range) (c : ZMod p) (x : V) : F a (c • x) = c • F a x :=
    ((F a).toZModLinearMap p).map_smul' c x
  let ρ : φ.range →* Plane.Mat (ZMod p) :=
    { toFun := fun a i j => eV.symm (F a (u j)) i
      map_one' := by
        ext i j
        have h1 : eV.symm (u j) = fun k => if k = j then 1 else 0 := by
          apply eV.injective
          rw [eV.apply_symm_apply]
          change u j = φv (fun k => if k = j then 1 else 0)
          fin_cases j <;> simp [φv, u]
        change eV.symm (u j) i = (1 : Plane.Mat (ZMod p)) i j
        rw [h1,Matrix.one_apply]
      map_mul' := fun a b => by
        ext i j
        have hb : F b (u j) = eV.symm (F b (u j)) 0 • u 0 + eV.symm (F b (u j)) 1 • u 1 :=
          (eV.apply_symm_apply (F b (u j))).symm
        have hab : F (a * b) (u j) =
            eV.symm (F b (u j)) 0 • F a (u 0) + eV.symm (F b (u j)) 1 • F a (u 1) := by
          change F a (F b (u j)) = _
          conv_lhs => rw [hb]
          rw [(F a).map_add,F_smul,F_smul]
        have heq : eV.symm (F (a * b) (u j)) = fun k =>
            eV.symm (F b (u j)) 0 * eV.symm (F a (u 0)) k +
            eV.symm (F b (u j)) 1 * eV.symm (F a (u 1)) k := by
          apply eV.injective
          rw [eV.apply_symm_apply,hab]
          have h0 := (eV.apply_symm_apply (F a (u 0))).symm
          have h1 := (eV.apply_symm_apply (F a (u 1))).symm
          conv_lhs => rw [h0,h1]
          change eV.symm (F b (u j)) 0 • (eV.symm (F a (u 0)) 0 • e0 + eV.symm (F a (u 0)) 1 • e1) +
            eV.symm (F b (u j)) 1 • (eV.symm (F a (u 1)) 0 • e0 + eV.symm (F a (u 1)) 1 • e1) =
            (eV.symm (F b (u j)) 0 * eV.symm (F a (u 0)) 0 + eV.symm (F b (u j)) 1 * eV.symm (F a (u 1)) 0) • e0 +
            (eV.symm (F b (u j)) 0 * eV.symm (F a (u 0)) 1 + eV.symm (F b (u j)) 1 * eV.symm (F a (u 1)) 1) • e1
          simp only [smul_add,add_smul,← mul_smul]
          abel
        change eV.symm (F (a * b) (u j)) i =
          ∑ k : Fin 2, eV.symm (F a (u k)) i * eV.symm (F b (u j)) k
        rw [heq,Fin.sum_univ_two]
        ring }
  have inj : Function.Injective ρ := by
    intro a b h
    have hu (j : Fin 2) : F a (u j) = F b (u j) :=
      eV.symm.injective (funext fun i => congrFun (congrFun h i) j)
    apply Subtype.ext
    apply DFunLike.ext
    intro x
    have hxV : Additive.ofMul x =
        eV.symm (Additive.ofMul x) 0 • u 0 + eV.symm (Additive.ofMul x) 1 • u 1 :=
      (eV.apply_symm_apply (Additive.ofMul x)).symm
    have hL : F a (Additive.ofMul x) = F b (Additive.ofMul x) := by
      rw [hxV,(F a).map_add,(F b).map_add,F_smul,F_smul,F_smul,F_smul,hu 0,hu 1]
    exact congrArg Additive.toMul hL
  have : Finite φ.range := Finite.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have : Group.IsSolvable φ.range := Group.isSolvable_of_surjective φ.rangeRestrict_surjective
  have hr := card_range_dvd φ
  have hp' : p ∣ Nat.card P := by rw [hq]; exact dvd_pow_self _ (by decide)
  exact Plane.image_commutes ρ inj ((hc.coprime_dvd_left hp').coprime_dvd_right hr)
    (Odd.of_dvd_nat ho hr)

def delta (a : MulAut P) : P →* P where
  toFun x := a x / x
  map_one' := by rw [map_one,div_one]
  map_mul' x y := by rw [map_mul,div_mul_div_comm]

omit [Finite P] in
lemma delta_ker (a : MulAut P) (x : P) : x ∈ (delta a).ker ↔ a x = x :=
  div_eq_one

omit [Finite P] [Finite H] in
lemma delta_disjoint (φ : H →* MulAut P) (hc : Nat.Coprime (Nat.card P) (Nat.card H)) (g : H) :
    Disjoint (delta (φ g)).ker (delta (φ g)).range := by
  apply disjoint_def.mpr
  rintro x hx ⟨y,hy⟩
  have hxy : φ g y = x*y := div_eq_iff_eq_mul.mp hy
  have fix := (delta_ker _ _).mp hx
  have he (i : ℕ) : φ (g^i) y = x^i*y := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' g,map_mul,MulAut.mul_apply,ih,map_mul,map_pow,fix,hxy,pow_succ,mul_assoc]
  have hh := he (Nat.card H)
  rw [pow_card_eq_one',map_one,MulAut.one_apply] at hh
  have h1 : x^Nat.card H = 1 := mul_right_cancel (hh.symm.trans (one_mul y).symm)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_natCard x)
    (orderOf_dvd_of_pow_eq_one h1))

def invariantLine (φ : H →* MulAut P) (L : Subgroup P) :=
  ∀ g : H, ∀ x ∈ L, φ g x ∈ L

def restrictLine (φ : H →* MulAut P) (L : Subgroup P) (hl : invariantLine φ L) : H →* MulAut L where
  toFun g :=
    { toFun := fun x => ⟨φ g x.val,hl _ _ x.2⟩
      invFun := fun x => ⟨φ g⁻¹ x.val,hl _ _ x.2⟩
      left_inv := fun x => Subtype.ext (by
        change φ g⁻¹ (φ g x.val) = _
        rw [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl)
      right_inv := fun x => Subtype.ext (by
        change φ g (φ g⁻¹ x.val) = _
        rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl)
      map_mul' := fun x y => Subtype.ext (map_mul (φ g) x.val y.val) }
  map_one' := DFunLike.ext _ _ fun x => Subtype.ext (by
    change φ 1 x.val = _; rw [map_one]; rfl)
  map_mul' := fun g h => DFunLike.ext _ _ fun x => Subtype.ext (by
    change φ (g*h) x.val = φ g (φ h x.val); rw [map_mul]; rfl)

lemma free_shape (φ : H →* MulAut P) (hab : IsMulCommutative φ.range)
    (h : ∀ g : H, ∀ x : P, x ≠ 1 → φ g x = x → φ g = 1) : FreeShape φ φ.ker := by
  classical
  have : Finite φ.range := Finite.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  refine ⟨⟨inferInstance,?_⟩,?_,?_⟩
  · intro a ha
    have he := Group.Abelianization.commutator_le_ker φ.rangeRestrict ha
    exact congrArg Subtype.val (show φ.rangeRestrict a = 1 from he)
  · rw [index_ker]
    let S := ({1} : Set P)ᶜ
    have hs (g : φ.range) (x : P) (hx : x ∈ S) : g • x ∈ S := by
      exact fun he => hx (g.val.injective ((show g.val x = 1 from he).trans (map_one g.val).symm))
    have hc : Nat.card S = Nat.card P - 1 := by
      change (({1} : Set P)ᶜ).ncard = _
      rw [Set.ncard_compl,Set.ncard_singleton]
    rw [← hc,← mul_one (Nat.card S)]
    refine orbitSum S hs _ 1 ?_
    intro x hx
    have he : MulAction.stabilizer φ.range x = ⊥ := by
      refine eq_bot_iff.mpr ?_
      rintro ⟨a,g,rfl⟩ hg
      exact Subtype.ext (h g x hx (MulAction.mem_stabilizer_iff.mp hg))
    rw [he,index_bot,mul_one]
  intro z
  by_cases hb : both φ.ker z
  · have he : Common φ z.val.1 z.val.2 ≃ P :=
      Equiv.subtypeUnivEquiv fun x => by
        rw [show φ z.val.1 = 1 from hb.1,show φ z.val.2 = 1 from hb.2]
        exact ⟨rfl,rfl⟩
    rw [Nat.card_congr he,mark,ite_eq_left hb,mul_one]
    have : 0 < Nat.card P := Nat.card_pos
    omega
  rw [mark,ite_eq_right hb,mul_zero,add_zero]
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨1,map_one _,map_one _⟩,?_⟩
  intro x
  apply Subtype.ext
  change x.val = 1
  by_contra hn
  exact hb ⟨h _ _ hn x.2.1,h _ _ hn x.2.2⟩

lemma prime_line {L : Type} [CommGroup L] [Finite L] (hp : Nat.Prime p)
    (hl : Nat.card L = p) (ψ : H →* MulAut L) :
    IsCyclic (H ⧸ ψ.ker) ∧ ψ.ker.index ∣ p-1 ∧
    ∀ z : Pairs H, Nat.card (Common ψ z.val.1 z.val.2) = 1+(p-1)*mark ψ.ker z := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic L := isCyclic_of_prime_card hl
  have : Fact (Nat.card L).Prime := ⟨hl.symm ▸ hp⟩
  have : IsCyclic (MulAut L) := isCyclic_of_injective
    (IsCyclic.mulAutMulEquiv L).toMonoidHom (IsCyclic.mulAutMulEquiv L).injective
  have : IsCyclic ψ.range := inferInstance
  have hf (g : H) (x : L) (hn : x ≠ 1) (hx : ψ g x = x) : ψ g = 1 := by
    apply DFunLike.ext
    intro y
    obtain ⟨i,rfl⟩ := mem_zpowers_of_prime_card hl hn (g' := y)
    rw [map_zpow,hx]
    rfl
  have hs := free_shape ψ (inferInstance : IsMulCommutative ψ.range) hf
  rw [← hl]
  exact ⟨isCyclic_of_injective (QuotientGroup.quotientKerEquivRange ψ).toMonoidHom
    (QuotientGroup.quotientKerEquivRange ψ).injective,hs.2.1,hs.2.2⟩


open scoped IsMulCommutative in
lemma line_pair (φ : H →* MulAut P) (hp : Nat.Prime p)
    {L M : Subgroup P} (hl : invariantLine φ L) (hm : invariantLine φ M)
    (hL : Nat.card L = p) (hM : Nat.card M = p) (h : IsComplement' L M)
    (hij : (restrictLine φ L hl).ker.index ≤ (restrictLine φ M hm).ker.index) :
    ∃ (A B : Subgroup H) (_ : A.Normal) (_ : B.Normal),
      IsCyclic (H ⧸ A) ∧ IsCyclic (H ⧸ B) ∧ LineShape φ p A B := by
  let α := restrictLine φ L hl
  let β := restrictLine φ M hm
  let A := α.ker
  let B := β.ker
  obtain ⟨ca,da,fa⟩ := prime_line hp hL α
  obtain ⟨cb,db,fb⟩ := prime_line hp hM β
  have dm : (A ⊓ B : Subgroup H).index ∣ A.index * B.index := by
    rw [← relIndex_mul_index (inf_le_right : A ⊓ B ≤ B),inf_relIndex_right]
    exact mul_dvd_mul_right (relIndex_dvd_index_of_normal A B) _
  refine ⟨A,B,inferInstance,inferInstance,ca,cb,hij,da,db,dm,?_⟩
  intro z
  let e : L × M ≃ P := Equiv.ofBijective (fun x => x.1.val * x.2.val) h
  have hf (s : H) (x : L × M) : φ s (e x) = e x ↔ α s x.1 = x.1 ∧ β s x.2 = x.2 := by
    have he : φ s (e x) = e (α s x.1, β s x.2) := map_mul (φ s) _ _
    rw [he,e.injective.eq_iff,Prod.ext_iff]
  have eq : Common α z.val.1 z.val.2 × Common β z.val.1 z.val.2 ≃
      Common φ z.val.1 z.val.2 :=
    Equiv.subtypeProdEquivProd.symm.trans (Equiv.subtypeEquiv e fun x => by
      rw [hf,hf]
      tauto)
  have he : mark (A ⊓ B) z = mark A z * mark B z := by
    classical
    have hb : both (A ⊓ B) z ↔ both A z ∧ both B z := by
      unfold both
      simp only [mem_inf]
      tauto
    unfold mark
    by_cases ha : both A z <;> by_cases hb' : both B z <;> simp [hb,ha,hb']
  rw [← Nat.card_congr eq,Nat.card_prod,fa,fb,he]
  change (1+(p-1)*mark A z)*(1+(p-1)*mark B z) = _
  ring

theorem image_theorem : ImageTheorem := by
  intro P H commP finP groupH finH solvH φ p hp hP ho hc
  have : Fact p.Prime := ⟨hp⟩
  have hab := plane_comm φ hp hP ho hc
  by_cases free : ∀ g : H, ∀ x : P, x ≠ 1 → φ g x = x → φ g = 1
  · have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by
      rcases hP with h|h <;> rw [h] <;> nlinarith [hp.one_lt])
    exact Or.inl ⟨free_cyclic φ hab free,free_shape φ hab free⟩
  push Not at free
  obtain ⟨g,x,hx,hfix,hn⟩ := free
  let d := delta (φ g)
  have h1 : 1 < Nat.card d.ker := d.ker.one_lt_card_iff_ne_bot.mpr fun h =>
    hx (mem_bot.mp (show x ∈ (⊥ : Subgroup P) from h ▸ (delta_ker _ x).mpr hfix))
  have h2 : Nat.card d.ker < Nat.card P := by
    rw [← card_top (G := P)]
    apply card_lt_of_lt
    refine lt_top_iff_ne_top.mpr fun h => hn (DFunLike.ext _ _ fun y => ?_)
    exact (delta_ker _ _).mp (show y ∈ d.ker from h.symm ▸ mem_top _)
  have hq := hP.resolve_left fun he => by
    rcases (Nat.dvd_prime hp).mp (d.ker.card_subgroup_dvd_card.trans (dvd_of_eq he)) with h|h <;>
      omega
  have hd : Nat.card d.ker = p := by
    obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).mp
      (d.ker.card_subgroup_dvd_card.trans (dvd_of_eq hq))
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
    · rw [he,pow_zero] at h1; omega
    · exact he.trans (pow_one p)
    exact (h2.ne (he.trans hq.symm)).elim
  have hR : Nat.card d.range = p := by
    have h := kernel_card d
    rw [hd,hq,sq] at h
    exact Nat.eq_of_mul_eq_mul_right hp.pos h
  have comm (a : H) (y : P) : φ g (φ a y) = φ a (φ g y) :=
    DFunLike.congr_fun (congrArg Subtype.val
      (hab.is_comm.comm (φ.rangeRestrict g) (φ.rangeRestrict a))) y
  have hK : invariantLine φ d.ker := by
    intro a y hy
    rw [show d = delta (φ g) from rfl,delta_ker,comm,(delta_ker _ _).mp hy]
  have hI : invariantLine φ d.range := by
    rintro a _ ⟨y,rfl⟩
    exact ⟨φ a y,by change φ g (φ a y)/φ a y = φ a (φ g y/y); rw [comm,map_div]⟩
  have hC : IsComplement' d.ker d.range :=
    isComplement'_of_card_mul_and_disjoint (by rw [hd,hR,hq,sq]) (delta_disjoint φ hc g)
  refine Or.inr ⟨hq,?_⟩
  rcases le_total (restrictLine φ d.ker hK).ker.index (restrictLine φ d.range hI).ker.index
    with h|h
  · exact line_pair φ hp hK hI hd hR hC h
  exact line_pair φ hp hI hK hR hd hC.symm h

theorem group_laws : Laws realized actualTrace := realized_laws image_theorem

end Kourovka2052.Phase2
