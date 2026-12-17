module

public import Kourovka2052.ChiefArrows

@[expose] public section

/-! The order 268119 exclusion via a fifth root of unity acting on classes. -/

namespace Kourovka2052.Phase2

open Subgroup

variable {G : Type*} [Group G]

def powerClasses (e : ℕ) : Function.End (ConjClasses G) :=
  Quotient.lift (fun x : G => ConjClasses.mk (x^e)) fun _ _ h =>
    ConjClasses.mk_eq_mk_iff_isConj.mpr (IsConj.pow e h)

lemma powerClasses_iter (e i : ℕ) (x : G) :
    (powerClasses e ^ i) (ConjClasses.mk x) = ConjClasses.mk (x ^ (e^i)) := by
  induction i with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ i ih =>
    rw [pow_succ' (powerClasses e)]
    change powerClasses e ((powerClasses e ^ i) (ConjClasses.mk x)) = _
    rw [ih,pow_succ,pow_mul]
    rfl

lemma conjugate_iter {e : ℕ} {x g : G} (h : g*x*g⁻¹ = x^e) (i : ℕ) :
    (g^i)*x*(g^i)⁻¹ = x^(e^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      _ = g * (g^i * x * (g^i)⁻¹) * g⁻¹ := by rw [pow_succ' g]; group
      _ = _ := by rw [ih, ← conj_pow, h, ← pow_mul, pow_succ']

lemma power_eq_of_fixed [Finite G] {e j : ℕ} {x : G}
    (he : e^j ≡ 1 [MOD Nat.card G]) (hj : j.Coprime (Nat.card G))
    (hf : powerClasses e (ConjClasses.mk x) = ConjClasses.mk x) : x^e = x := by
  obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    (show ConjClasses.mk x = ConjClasses.mk (x^e) from hf.symm))
  have hg' : Commute (g^j) x := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [conjugate_iter hg, pow_eq_pow_of_modEq he pow_card_eq_one',pow_one]
  obtain ⟨i,hi⟩ := exists_pow_eq_self_of_coprime (hj.coprime_dvd_right (orderOf_dvd_natCard g))
  have hc := hg'.pow_left i
  rw [hi] at hc
  exact hg.symm.trans (mul_inv_eq_iff_eq_mul.mpr hc)

lemma inv_class_odd [Finite G] (ho : Odd (Nat.card G)) {x : G}
    (h : IsConj x x⁻¹) : x = 1 := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  have hc : Commute (g^2) x := by
    apply mul_inv_eq_iff_eq_mul.mp
    calc
      _ = g * (g*x*g⁻¹) * g⁻¹ := by rw [sq, mul_inv_rev]; simp only [mul_assoc]
      _ = x := by rw [hg, ← conj_inv, hg, inv_inv]
  have h2 : Nat.Coprime 2 (Nat.card G) := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun hd => by have := Nat.odd_iff.mp ho; have := Nat.mod_eq_zero_of_dvd hd; omega)
  obtain ⟨i,hi⟩ := exists_pow_eq_self_of_coprime (h2.coprime_dvd_right (orderOf_dvd_natCard g))
  have ht := hc.pow_left i
  rw [hi] at ht
  have hx : x = x⁻¹ := (mul_inv_eq_iff_eq_mul.mpr ht).symm.trans hg
  have he : x^2 = 1 := by rw [sq, mul_eq_one_iff_inv_eq]; exact hx.symm
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h2
    (orderOf_dvd_of_pow_eq_one he) (orderOf_dvd_natCard x))

lemma factor_at {p a : ℕ} (hp : Nat.Prime p) (ha : 0 < a) (hd : p^a ∣ Nat.card G)
    (hn : ¬ p^(a+1) ∣ Nat.card G) [Finite G] : Factor.Real ⟨p,a⟩ (Nat.card G) := by
  have h₁ := (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hd
  have h₂ := mt (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr hn
  exact ⟨hp,(dvd_pow_self _ ha.ne').trans hd,by change a = (Nat.card G).factorization p; omega⟩

theorem exclude268119 [Finite G] (hn : Nat.card G = 268119) (hk : classes G = 5975) :
    False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  let P : Sylow 31 G := default
  let Q : Sylow 3 G := default
  have hp : Nat.card P = 29791 :=
    sylowSize (factor_at (p := 31) (a := 3) (by decide) (by decide)
      (by rw [hn]; decide) (by rw [hn]; decide)) P
  have hq : Nat.card Q = 9 :=
    sylowSize (factor_at (p := 3) (a := 2) (by decide) (by decide)
      (by rw [hn]; decide) (by rw [hn]; decide)) Q
  have hi : P.1.index = 9 := by rw [index_eq_card_div,hn,hp]
  have hc : Nat.card (Sylow 31 G) = 1 := by
    have hd := P.card_dvd_index
    rw [hi] at hd
    have hle := Nat.le_of_dvd (by decide : 0 < 9) hd
    have := mod_count G 31
    omega
  have : P.1.Normal :=
    normalizer_eq_top_iff.mp (index_eq_one.mp (P.card_eq_index_normalizer.symm.trans hc))
  have hab : IsMulCommutative (G ⧸ P.1) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hi
  have dis : Disjoint Q.1 P.1 :=
    disjoint_of_coprime_natCard (by rw [hq,hp]; decide)
  let f : Function.End (ConjClasses G) := powerClasses 10945
  have he : 10945^5 ≡ 1 [MOD Nat.card G] := by rw [hn]; decide +kernel
  have h5 : f ^ 5 ^ 1 = 1 := by
    rw [pow_one]
    funext c
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
    change (powerClasses 10945 ^ 5) (ConjClasses.mk x) = ConjClasses.mk x
    rw [powerClasses_iter,pow_eq_pow_of_modEq he pow_card_eq_one',pow_one]
  have fixed (x : Q.1) : f (ConjClasses.mk x.val) = ConjClasses.mk x.val := by
    change ConjClasses.mk (x.val^10945) = _
    have h9 : x.val^9 = 1 := by
      have h := pow_card_eq_one' (x := x)
      rw [hq] at h
      exact congrArg Subtype.val h
    rw [pow_eq_pow_of_modEq (show 10945 ≡ 1 [MOD 9] by decide) h9,pow_one]
  let j (x : Q.1) : Function.fixedPoints f := ⟨ConjClasses.mk x.val, fixed x⟩
  have inj : Function.Injective j := by
    intro x y h
    obtain ⟨a,ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
      (show ConjClasses.mk x.val = ConjClasses.mk y.val from congrArg Subtype.val h))
    let π := QuotientGroup.mk' P.1
    have e := congrArg π ha
    rw [map_mul,map_mul,map_inv,hab.is_comm.comm (π a) (π x.val),
      mul_assoc,mul_inv_cancel,mul_one] at e
    have hm : x.val⁻¹*y.val ∈ P.1 := by
      rw [← QuotientGroup.ker_mk' P.1]
      change π _ = 1
      rw [map_mul,map_inv,e,inv_mul_cancel]
    have hz : x.val⁻¹*y.val = 1 :=
      dis.le_bot (show x.val⁻¹*y.val ∈ Q.1 ⊓ P.1 from
        ⟨Q.1.mul_mem (Q.1.inv_mem x.property) y.property,hm⟩)
    exact Subtype.ext (inv_mul_eq_one.mp hz)
  have surj : Function.Surjective j := by
    rintro ⟨c,hc'⟩
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
    have he' := power_eq_of_fixed he (by rw [hn]; decide) (x := x) hc'
    have hx : x^10944 = 1 := by
      apply mul_right_cancel (b := x)
      rw [one_mul,← pow_succ]
      exact he'
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_natCard x)
    rw [hn,show Nat.gcd 10944 268119 = 3^2 by decide] at hd
    have hz : IsPGroup 3 (zpowers x) :=
      IsPGroup.of_card_dvd_pow (n := 2) (by rw [Nat.card_zpowers]; exact hd)
    obtain ⟨S,hS⟩ := hz.exists_le_sylow
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G S Q
    have hm : g*x*g⁻¹ ∈ Q.1 := by
      rw [← hg]
      exact ⟨x,hS (mem_zpowers x),rfl⟩
    exact ⟨⟨_,hm⟩,Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr
      (isConj_iff.mpr ⟨g,rfl⟩).symm)⟩
  let _ := Fintype.ofFinite (ConjClasses G)
  have hv := Equiv.Perm.card_fixedPoints_modEq (p := 5) (n := 1) h5
  have hfp : ∀ (inst : Fintype (Function.fixedPoints f)),
      @Fintype.card _ inst = Nat.card (Function.fixedPoints f) :=
    fun inst => (@Nat.card_eq_fintype_card _ inst).symm
  have hc' := Nat.card_congr (Equiv.ofBijective j ⟨inj,surj⟩)
  rw [← Nat.card_eq_fintype_card,hfp,← hc',hq] at hv
  change classes G ≡ 9 [MOD 5] at hv
  rw [hk] at hv
  exact (by decide : ¬ (5975 ≡ 9 [MOD 5])) hv

end Kourovka2052.Phase2
