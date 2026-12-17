module

public import Kourovka2052.ThreeCenter

@[expose] public section

/-! Counting invariant classes using the center and the abelianization. -/

namespace Kourovka2052.Phase2
open scoped IsMulCommutative
open Subgroup
open scoped commutatorElement

variable {X : Type} [Group X] [Finite X]

lemma noncentral_mass (hn : Nat.card X = 243) (hk : classes X = 99)
    {x : X} (hx : x ∉ center X) :
    cent x = 81 ∧ ∀ y : X, IsConj x y ↔ y*x⁻¹ ∈ _root_.commutator X := by
  let D := _root_.commutator X
  obtain ⟨hD,hd⟩ := derived243 hn hk
  have hc : centralizer ({x} : Set X) ≠ ⊤ := fun h =>
    hx (centralizer_eq_top_iff_subset.mp h (Set.mem_singleton x))
  have hf : PrimeFloor 3 (Nat.card X) := by rw [hn]; exact floor_power (n := 5) Nat.prime_three
  have he := center243 hn hk
  have hi := prime_step Nat.prime_three (center X) hf (by rw [he,hn]; decide) _
    (center_le_centralizer _) hx (mem_centralizer_singleton_iff.mpr rfl)
  have hl := hf.le (index_dvd_card _) (one_lt_index_of_ne_top hc)
  have h := (centralizer ({x} : Set X)).index_mul_card
  rw [le_antisymm hi hl,hn] at h
  refine ⟨by unfold cent; omega,fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨g,rfl⟩ := isConj_iff.mp hy
    exact commutator_mem_commutator (mem_top g) (mem_top x)
  intro hy
  obtain ⟨g,hg⟩ : ∃ g : X, g*x ≠ x*g := by
    by_contra! h'
    exact hx (mem_center_iff.mpr h')
  let z : D := ⟨⁅g,x⁆,commutator_mem_commutator (mem_top _) (mem_top _)⟩
  have hz : z ≠ 1 := fun e => hg (commutatorElement_eq_one_iff_mul_comm.mp
    (congrArg Subtype.val e))
  obtain ⟨n,hpow⟩ := mem_powers_of_prime_card (p := 3) hD hz (g' := (⟨_,hy⟩ : D))
  have hh : ⁅g,x⁆^n = y*x⁻¹ := congrArg Subtype.val hpow
  have hcomm : Commute g ⁅g,x⁆ := mem_center_iff.mp (hd z.2) g
  rw [hcomm.commutatorElement_pow_left,commutatorElement_def] at hh
  exact isConj_iff.mpr ⟨g^n,mul_right_cancel hh⟩

def abDelta (σ : MulAut X) : X →* X ⧸ _root_.commutator X :=
  let π := QuotientGroup.mk' (_root_.commutator X)
  { toFun := fun x => π (σ x) / π x
    map_one' := by simp
    map_mul' := by
      intro x y
      have hcomm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
        (le_refl (_root_.commutator X))).is_comm.comm
      rw [map_mul,map_mul,map_mul]
      calc (π (σ x) * π (σ y)) / (π x * π y)
          = (π (σ x) * π (σ y)) * ((π y)⁻¹ * (π x)⁻¹) := by rw [div_eq_mul_inv,mul_inv_rev]
        _ = π (σ x) * (π (σ y) * ((π x)⁻¹ * (π y)⁻¹)) := by rw [hcomm (π y)⁻¹ (π x)⁻¹,mul_assoc]
        _ = π (σ x) * ((π x)⁻¹ * (π (σ y) * (π y)⁻¹)) := by
            rw [← mul_assoc (π (σ y)),hcomm (π (σ y)) (π x)⁻¹,mul_assoc]
        _ = (π (σ x) / π x) * (π (σ y) / π y) := by
            rw [← mul_assoc,div_eq_mul_inv,div_eq_mul_inv] }

def centerDelta (σ : MulAut X) : center X →* X where
  toFun x := σ x.val * x.val⁻¹
  map_one' := by simp
  map_mul' x y := by
    change σ (x.val*y.val)*(x.val*y.val)⁻¹ = σ x.val*x.val⁻¹*(σ y.val*y.val⁻¹)
    rw [map_mul,mul_inv_rev,mul_assoc (σ x.val),mul_assoc (σ x.val),
      ← mem_center_iff.mp ((center X).inv_mem x.2) (σ y.val*y.val⁻¹)]
    group

omit [Finite X] in
lemma in_abDelta (σ : MulAut X) (x : X) :
    x ∈ (abDelta σ).ker ↔ σ x * x⁻¹ ∈ _root_.commutator X := by
  let π := QuotientGroup.mk' (_root_.commutator X)
  change π (σ x) / π x = 1 ↔ _
  rw [div_eq_mul_inv,← map_inv,← map_mul,← MonoidHom.mem_ker,QuotientGroup.ker_mk']

omit [Finite X] in
lemma centerDelta_ker (σ : MulAut X) (x : center X) :
    x ∈ (centerDelta σ).ker ↔ σ x.val = x.val := mul_inv_eq_one

variable {G : Type} [Group G] [Finite G] (A : Subgroup G) [A.Normal] (b : G)

theorem center_count (hn : Nat.card A = 243) (hk : classes A = 99) :
    let σ := MulAut.conjNormal (H := A) b
    3*fixed A b + Nat.card ((abDelta σ).ker.subgroupOf (center A)) =
    Nat.card (abDelta σ).ker + 3*Nat.card (centerDelta σ).ker := by
  classical
  intro σ
  let _ := Fintype.ofFinite A
  let E := (abDelta σ).ker
  let Z := center A
  let w (c : ConjClasses A) := if classAction A b c = c then 1 else (0 : ℕ)
  let U (x : A) := x ∈ Z ∧ x ∈ E
  let W (x : A) := x ∈ Z ∧ σ x = x
  have hu : Nat.card {x : A // U x} = Nat.card (E.subgroupOf Z) :=
    Nat.card_congr ⟨fun x => ⟨⟨x.val,x.2.1⟩,x.2.2⟩,
      fun x => ⟨x.val.val,x.val.2,x.2⟩,fun _ => rfl,fun _ => rfl⟩
  have hw : Nat.card {x : A // W x} = Nat.card (centerDelta σ).ker :=
    Nat.card_congr ⟨fun x => ⟨⟨x.val,x.2.1⟩,(centerDelta_ker _ _).mpr x.2.2⟩,
      fun x => ⟨x.val.val,x.val.2,(centerDelta_ker _ _).mp x.2⟩,fun _ => rfl,fun _ => rfl⟩
  have weight : (∑ c, w c) = fixed A b := by
    refine (Finset.sum_congr rfl fun c _ => ?_).trans
      (indicator_card (fun c : ConjClasses A => c ∈ Function.fixedPoints (classAction A b)))
    have h' : (c ∈ Function.fixedPoints (classAction A b)) ↔ classAction A b c = c := Iff.rfl
    by_cases h : classAction A b c = c <;> simp only [w, h', h, ↓reduceIte]
  have he (x : A) :
      3*(w (ConjClasses.mk x)*cent x) + 243*(if U x then 1 else 0) =
      243*(if x ∈ E then 1 else 0) + 729*(if W x then 1 else 0) := by
    have eq : classAction A b (ConjClasses.mk x) = ConjClasses.mk x ↔ IsConj x (σ x) :=
      eq_comm.trans ConjClasses.mk_eq_mk_iff_isConj
    by_cases hz : x ∈ Z
    · have hc : cent x = 243 := by
        rw [cent,centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hz),card_top,hn]
      have hh : IsConj x (σ x) ↔ σ x = x := by
        rw [isConj_iff]
        constructor
        · rintro ⟨y,hy⟩
          rw [mem_center_iff.mp hz y,mul_inv_cancel_right] at hy
          exact hy.symm
        exact fun h => ⟨1,by rw [one_mul,inv_one,mul_one,h]⟩
      simp only [w,eq,hh,U,W,hz,true_and,hc]
      split_ifs <;> decide
    obtain ⟨hc,hh⟩ := noncentral_mass hn hk hz
    have h : IsConj x (σ x) ↔ x ∈ E := (hh _).trans (in_abDelta σ x).symm
    simp only [w,eq,h,U,W,hz,false_and,hc,↓reduceIte]
    split_ifs <;> decide
  have hh := Finset.sum_congr (show (Finset.univ : Finset A) = Finset.univ from rfl) (fun x _ => he x)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,class_weight,weight,hn,← Finset.mul_sum,
    indicator_card,hu,Finset.sum_add_distrib,← Finset.mul_sum,indicator_card,← Finset.mul_sum,
    indicator_card,hw] at hh
  change 3*fixed A b + Nat.card (E.subgroupOf Z) = Nat.card E + 3*Nat.card (centerDelta σ).ker
  omega

lemma delta_bounds (hn : Nat.card A = 243) (hk : classes A = 99)
    (L : Subgroup A) (hl : Nat.card L = 27) (_hd : _root_.commutator A ≤ L)
    (hm : ∀ x : A, (MulAut.conjNormal b x : A)*x⁻¹ ∈ L) :
    let σ := MulAut.conjNormal (H := A) b
    27 ≤ Nat.card (abDelta σ).ker ∧
    (Nat.card ((abDelta σ).ker.subgroupOf (center A)) = 27 →
      9 ≤ Nat.card (centerDelta σ).ker) := by
  intro σ
  let D := _root_.commutator A
  let π := QuotientGroup.mk' D
  have hD : Nat.card D = 3 := (derived243 hn hk).1
  have hker : π.ker ≤ L := by rw [QuotientGroup.ker_mk']; exact _hd
  have hl' : Nat.card (L.map π) = 9 := by
    have hh := (L.map π).index_mul_card
    rw [index_map_eq L (QuotientGroup.mk'_surjective D) hker,
      index_eq_card_div,hn,hl,← D.index_eq_card,index_eq_card_div,hD,hn] at hh
    omega
  have hle : (abDelta σ).range ≤ L.map π := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,hm x,by change π (σ x*x⁻¹) = π (σ x)/π x; rw [map_mul,map_inv,div_eq_mul_inv]⟩
  have he := kernel_card (abDelta σ)
  rw [hn] at he
  have hu := (Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hle)).trans_eq hl'
  constructor
  · nlinarith
  intro h
  have ht : (abDelta σ).ker.subgroupOf (center A) = ⊤ :=
    eq_of_le_of_card_ge le_top (by rw [card_top,center243 hn hk,h])
  have hle' : (centerDelta σ).range ≤ D := by
    rintro _ ⟨x,rfl⟩
    exact (in_abDelta σ x.val).mp (show x ∈ (abDelta σ).ker.subgroupOf (center A) from
      ht.symm ▸ mem_top _)
  have hu' := (Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hle')).trans_eq hD
  have hc := kernel_card (centerDelta σ)
  rw [center243 hn hk] at hc
  nlinarith

end Kourovka2052.Phase2
