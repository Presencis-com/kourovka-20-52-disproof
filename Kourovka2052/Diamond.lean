module

public import Kourovka2052.FixedCenter
public import Kourovka2052.HallExclusions
public import Kourovka2052.Correction

@[expose] public section

/-! The two cyclic projections at order 729. -/

namespace Kourovka2052.Phase2
open Subgroup
open scoped commutatorElement IsMulCommutative

variable {X : Type} [Group X] [Finite X]

lemma stable_three (σ : MulAut X) (D : Subgroup X) (hd : Nat.card D = 3)
    (hs : ∀ x ∈ D, σ x ∈ D) (ht : ∀ x : X, σ^[729] x = x) :
    ∀ x ∈ D, σ x = x := by
  classical
  let f : Function.End D := fun x => ⟨σ x.val,hs _ x.2⟩
  have hi (x : D) (n : ℕ) : ((f^n) x).val = σ^[n] x.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' f,Function.iterate_succ_apply']
      exact congrArg σ ih
  have h : f ^ 3 ^ 6 = 1 := by
    funext x
    exact Subtype.ext ((hi x 729).trans (ht _))
  let _ := Fintype.ofFinite D
  have he := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 6) h
  have hfp : ∀ (inst : Fintype (Function.fixedPoints f)),
      @Fintype.card _ inst = Nat.card (Function.fixedPoints f) :=
    fun inst => (@Nat.card_eq_fintype_card _ inst).symm
  rw [← Nat.card_eq_fintype_card,hfp,hd] at he
  have : Nonempty (Function.fixedPoints f) := ⟨⟨1,Subtype.ext (map_one σ)⟩⟩
  have hp : 0 < Nat.card (Function.fixedPoints f) := Nat.card_pos
  change 3%3 = Nat.card (Function.fixedPoints f)%3 at he
  have hsur := (@Subtype.val_injective D (fun x => f x = x)).bijective_of_nat_card_le
    (by change Nat.card D ≤ Nat.card (Function.fixedPoints f); omega)
  intro x hx
  obtain ⟨y,hy⟩ := hsur.2 (⟨x,hx⟩ : D)
  have hfix : f (⟨x,hx⟩ : D) = ⟨x,hx⟩ := by rw [← hy]; exact y.2
  exact congrArg Subtype.val hfix

lemma div243 {d : ℕ} (h : d ∣ 243) :
    d = 1 ∨ d = 3 ∨ d = 9 ∨ d = 27 ∨ d = 81 ∨ d = 243 := by
  obtain ⟨i,hi,hd⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (show d ∣ 3^5 from h)
  interval_cases i <;> norm_num at hd <;> omega

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
lemma iter_conj (A : Subgroup G) [A.Normal] (b : G) (hn : Nat.card G = 729) :
    ∀ x : A, (MulAut.conjNormal (H := A) b)^[729] x = x := by
  intro x
  have h (n : ℕ) : (MulAut.conjNormal (H := A) b)^[n] x = MulAut.conjNormal (b^n) x := by
    induction n with
    | zero => rw [pow_zero,map_one]; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ',map_mul]; rfl
  have hb : b^729 = 1 := hn ▸ pow_card_eq_one'
  rw [h,hb,map_one]
  rfl

set_option maxHeartbeats 600000 in
lemma center_row (A B : Subgroup G) [A.Normal] [B.Normal] (hn : Nat.card G = 729)
    (ha : A.index = 3) (hb : B.index = 9) (hi : (A ⊓ B : Subgroup G).index = 27)
    (hk : classes A = 99) (hc : _root_.commutator G ≤ A ⊓ B)
    (rows : classes G = 41 ∨ classes G = 233 ∨
      (classes G = 73 ∧ classes B = 17 ∧ classes (A ⊓ B : Subgroup G) = 27)) :
    False := by
  have hca : Nat.card A = 243 := by rw [card_by_index A,hn,ha]
  have hcb : Nat.card B = 81 := by rw [card_by_index B,hn,hb]
  have hn' : Nat.card (A ⊓ B : Subgroup G) = 27 := by rw [card_by_index,hn,hi]
  let L := B.subgroupOf A
  let M := A.subgroupOf B
  have hl : Nat.card L = 27 := by
    rw [← card_subtype A,subgroupOf_map_subtype,inf_comm]; exact hn'
  have hm : Nat.card M = 27 := by
    rw [← card_subtype B,subgroupOf_map_subtype]; exact hn'
  have he : ¬ B ≤ A := by
    intro h
    rw [inf_eq_right.mpr h,hb] at hi
    contradiction
  obtain ⟨b,hb',hbA⟩ := Set.not_subset.mp (show ¬(B : Set G) ⊆ A from he)
  let σ := MulAut.conjNormal (H := A) b
  let D := _root_.commutator A
  have hd : Nat.card D = 3 := (derived243 hca hk).1
  have hdl : D ≤ L := by
    apply map_le_iff_le_comap.mp
    rw [A.map_subtype_commutator]
    exact (commutator_mono le_top le_top).trans (hc.trans inf_le_right)
  have hmove (x : A) : σ x*x⁻¹ ∈ L :=
    (hc (commutator_mem_commutator (mem_top b) (mem_top x.val))).2
  have hfix := prime_formula A Nat.prime_three ha hbA
  have hz := center243 hca hk
  have heq := center_count A b hca hk
  have ⟨lo,lim⟩ := delta_bounds A b hca hk L hl hdl hmove
  let E := (abDelta σ).ker
  let J := E.subgroupOf (center A)
  let C := (centerDelta σ).ker
  change 3*fixed A b + Nat.card J = Nat.card E + 3*Nat.card C at heq
  change 27 ≤ Nat.card E at lo
  change Nat.card J = 27 → 9 ≤ Nat.card C at lim
  have ea := div243 (E.card_subgroup_dvd_card.trans (dvd_of_eq hca))
  have ja := div243 (J.card_subgroup_dvd_card.trans ((center A).card_subgroup_dvd_card.trans
    (dvd_of_eq hca)))
  have ca := div243 (C.card_subgroup_dvd_card.trans ((center A).card_subgroup_dvd_card.trans
    (dvd_of_eq hca)))
  have jl := (Nat.le_of_dvd Nat.card_pos J.card_subgroup_dvd_card).trans_eq hz
  have cl := (Nat.le_of_dvd Nat.card_pos C.card_subgroup_dvd_card).trans_eq hz
  have hE : Nat.card E = 27 ∨ Nat.card E = 81 ∨ Nat.card E = 243 := by omega
  have hJ : Nat.card J = 1 ∨ Nat.card J = 3 ∨ Nat.card J = 9 ∨ Nat.card J = 27 := by omega
  have hC : Nat.card C = 1 ∨ Nat.card C = 3 ∨ Nat.card C = 9 ∨ Nat.card C = 27 := by omega
  have cases' : classes G = 73 ∧ classes B = 17 ∧ classes (A ⊓ B : Subgroup G) = 27 ∧
      Nat.card E = 27 ∧ Nat.card J = 9 ∧ Nat.card C = 9 := by
    rcases rows with hG | hG | ⟨hG, hy, hv⟩
    · have hfa : fixed A b = 3 := by omega
      have hJ27 : Nat.card J = 27 := by omega
      have hC9 : 9 ≤ Nat.card C := lim hJ27
      omega
    · have hfa : fixed A b = 75 := by omega
      have hE243 : Nat.card E = 243 := by omega
      have hJ27 : Nat.card J = 27 := by omega
      have hC9 : 9 ≤ Nat.card C := lim hJ27
      omega
    · have hfa : fixed A b = 15 := by omega
      have hE27 : Nat.card E = 27 := by omega
      have hJ9 : Nat.card J = 9 := by
        rcases hJ with hJ | hJ | hJ | hJ
        · omega
        · omega
        · exact hJ
        · omega
      omega
  obtain ⟨_,hy,hv,_,hj,hcc⟩ := cases'
  have hkM : classes M = 27 := by
    let e : M ≃* (A ⊓ B : Subgroup G) :=
      { toFun := fun x => ⟨x.val.val,x.2,x.val.2⟩
        invFun := fun x => ⟨⟨x.val,x.2.2⟩,x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact (classes_equiv e).trans hv
  have : IsMulCommutative M := comm_of_classes (hkM.trans hm.symm)
  let t : B := ⟨b,hb'⟩
  have hf := prime_formula M Nat.prime_three (by rw [index_eq_card_div,hcb,hm]) (a := t) hbA
  rw [fixed_abelian] at hf
  have h3 : innerCent M t = 3 := by omega
  let K := L ⊓ (centralizer ({b} : Set G)).subgroupOf A
  have hK : Nat.card K = 3 := by
    rw [← h3,show M = A.subgroupOf B from rfl,inner_intersection]
    rw [← card_subtype A,map_inf _ _ _ A.subtype_injective,subgroupOf_map_subtype,
      subgroupOf_map_subtype]
    apply congrArg (fun U : Subgroup G => Nat.card U)
    change B ⊓ A ⊓ (centralizer ({b} : Set G) ⊓ A) =
      A ⊓ centralizer ({b} : Set G) ⊓ B
    exact le_antisymm (le_inf (le_inf (inf_le_left.trans inf_le_right)
      (inf_le_right.trans inf_le_left)) (inf_le_left.trans inf_le_left))
      (le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_left))
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_left)))
  have aux (U : Subgroup A) (hu : Nat.card U = 3) (hle : U ≤ L)
      (hs : ∀ x ∈ U, σ x ∈ U) : U = K := by
    have ht := stable_three σ U hu hs (iter_conj A b hn)
    refine eq_of_le_of_card_ge (le_inf hle ?_) (by rw [hu,hK])
    intro x hx
    exact mem_centralizer_singleton_iff.mpr
      (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (ht x hx))).symm
  have hdK := aux D hd hdl (fun _ hx => characteristic_iff_le_comap.mp
    (inferInstance : D.Characteristic) σ hx)
  have hr : Nat.card (centerDelta σ).range = 3 := by
    have hl' := kernel_card (centerDelta σ)
    change _ * Nat.card C = _ at hl'
    rw [hcc,hz] at hl'
    omega
  have hrK := aux _ hr (by rintro _ ⟨x,rfl⟩; exact hmove x.val) (by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨σ x.val,characteristic_iff_le_comap.mp centerCharacteristic σ x.2⟩,?_⟩
    change σ (σ x.val)*(σ x.val)⁻¹ = σ (σ x.val*x.val⁻¹)
    rw [map_mul,map_inv])
  have htop : J = ⊤ := top_le_iff.mp fun x _ => (in_abDelta σ x.val).mpr
    (show centerDelta σ x ∈ D from (hrK.trans hdK.symm) ▸ ⟨x, rfl⟩)
  rw [htop,card_top,hz] at hj
  contradiction

end Kourovka2052.Phase2

namespace Kourovka2052.Phase2
open Subgroup
open scoped IsMulCommutative

variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
lemma outside (N : Subgroup X) (hi : 1 < N.index) : ∃ a : X, a ∉ N := by
  by_contra! h
  exact hi.ne (index_eq_one.mpr (top_le_iff.mp fun a _ => h a)).symm

omit [Finite X] in
lemma pow_in (N : Subgroup X) [N.Normal] (a : X) {n : ℕ} (hn : N.index ∣ n) : a^n ∈ N := by
  rw [← QuotientGroup.ker_mk' N,MonoidHom.mem_ker,map_pow]
  exact orderOf_dvd_iff_pow_eq_one.mp ((_root_.orderOf_dvd_natCard _).trans hn)

lemma cube_fixes (N : Subgroup X) [N.Normal] [IsMulCommutative N]
    (hn : Nat.card X = 243) (hc : Nat.card N = 27) (a : X)
    (hf : fixed N a = 9) : a^3 ∈ centralizer (N : Set X) := by
  let σ := MulAut.conjNormal (H := N) a
  let d := delta σ
  have hk : Nat.card d.ker = 9 := by
    rw [fixed_abelian] at hf
    refine (Nat.card_congr (Equiv.subtypeEquivRight ?_)).trans hf
    intro x
    change x ∈ (delta σ).ker ↔ x.val ∈ centralizer ({a} : Set X)
    rw [delta_ker,Subtype.ext_iff,mem_centralizer_singleton_iff,Commute,SemiconjBy]
    exact mul_inv_eq_iff_eq_mul.trans eq_comm
  have hr : Nat.card d.range = 3 := by
    have h := kernel_card d
    rw [hk,hc] at h
    omega
  have hs : ∀ x ∈ d.range, σ x ∈ d.range := by
    rintro _ ⟨y,rfl⟩
    exact ⟨σ y,by change σ (σ y)/σ y = σ (σ y/y); rw [map_div]⟩
  have ht (x : N) : σ^[729] x = x := by
    have he (i : ℕ) : σ^[i] x = MulAut.conjNormal (a^i) x := by
      induction i with
      | zero => rw [pow_zero,map_one]; rfl
      | succ i ih => rw [Function.iterate_succ_apply',ih,pow_succ',map_mul]; rfl
    have ha : a^729 = 1 := orderOf_dvd_iff_pow_eq_one.mp
      ((_root_.orderOf_dvd_natCard a).trans (by rw [hn]; decide))
    rw [he,ha,map_one]
    rfl
  have hfix := stable_three σ d.range hr hs ht
  intro x hx
  let y : N := ⟨x,hx⟩
  have h1 : σ (d y) = d y := hfix _ ⟨y, rfl⟩
  have h2 : d y ^ 3 = 1 := by
    have hh := pow_card_eq_one' (x := (⟨d y, ⟨y, rfl⟩⟩ : d.range))
    rw [hr] at hh
    exact congrArg Subtype.val hh
  have h3 : σ y = d y*y := (div_mul_cancel _ _).symm
  have h4 : σ (σ (σ y)) = y := by
    calc σ (σ (σ y))
        = σ (σ (d y * y)) := by rw [h3]
      _ = σ (d y * (d y * y)) := by rw [map_mul, h1, h3]
      _ = d y * (d y * (d y * y)) := by rw [map_mul, h1, map_mul, h1, h3]
      _ = d y ^ 3 * y := by rw [pow_succ, sq, mul_assoc, mul_assoc]
      _ = y := by rw [h2, one_mul]
  have he : MulAut.conjNormal (a^3) y = y := by
    rw [map_pow,pow_succ,sq]
    exact h4
  exact (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val he)).symm

lemma cyclic_nine (N : Subgroup X) [N.Normal] [IsCyclic (X ⧸ N)] [IsMulCommutative N]
    (hn : Nat.card X = 243) (hi : N.index = 9) (hk : classes X = 67 ∨ classes X = 83) :
    False := by
  have hq : Nat.card (X ⧸ N) = 9 := hi
  have : Group.IsSolvable (X ⧸ N) := by
    have : IsMulCommutative (X ⧸ N) := (inferInstance : IsCyclic (X ⧸ N)).isMulCommutative
    infer_instance
  obtain ⟨K,hK,hp⟩ := prime_subgroup 9 (X ⧸ N) hq (by decide)
  let M := K.comap (QuotientGroup.mk' N)
  have hm : M.index = 3 := by
    rw [show M = K.comap _ from rfl,index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]
    exact Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_three
      (show K.index ∣ 3^2 from K.index_dvd_card.trans (dvd_of_eq hq))
  have hle : N ≤ M := by
    intro x hx
    change (QuotientGroup.mk' N) x ∈ K
    have hx1 : (QuotientGroup.mk' N) x = 1 :=
      MonoidHom.mem_ker.mp (by rw [QuotientGroup.ker_mk']; exact hx)
    rw [hx1]
    exact K.one_mem
  obtain ⟨a,ha⟩ := outside M (by omega)
  have he := square_transition N Nat.prime_three hi M hm hle ha
  have hc : Nat.card N = 27 := by rw [card_by_index N,hn,hi]
  have hmc : Nat.card M = 81 := by rw [card_by_index M,hn,hm]
  have hu := (classes_le M).trans_eq hmc
  have hf := fixed_dvd N a (classes_comm N)
  rw [classes_comm N,hc] at hf
  obtain ⟨j,hj,hd⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (show fixed N a ∣ 3^3 from hf)
  have hpow : fixed N a = 1 ∨ fixed N a = 3 ∨ fixed N a = 9 ∨ fixed N a = 27 := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl hd
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr (Or.inl hd))
    · exact Or.inr (Or.inr (Or.inr hd))
  have h9 : fixed N a = 9 := by omega
  have hpr := cyclic_square_formula N Nat.prime_three hi M hm hle ha
  have ht : (centralizer ({a^3} : Set X)).subgroupOf N = ⊤ := by
    apply top_le_iff.mp
    intro x _
    exact mem_centralizer_singleton_iff.mpr (cube_fixes N hn hc a h9 x.val x.2)
  rw [classes_comm N,h9,fixed_abelian,innerCent,ht,card_top,hc] at hpr
  omega

omit [Finite X] in
lemma cyclic_restrict (A B : Subgroup X) [B.Normal] [IsCyclic (X ⧸ B)] :
    IsCyclic (A ⧸ B.subgroupOf A) := by
  let f := (QuotientGroup.mk' B).comp A.subtype
  have h : f.ker = B.subgroupOf A := by
    ext a
    change a.val ∈ (QuotientGroup.mk' B).ker ↔ a.val ∈ B
    rw [QuotientGroup.ker_mk']
  let e := (QuotientGroup.quotientMulEquivOfEq h.symm).trans (QuotientGroup.quotientKerEquivRange f)
  exact isCyclic_of_injective e.toMonoidHom e.injective

lemma order9_row (A B : Subgroup X) [A.Normal] [B.Normal] [IsCyclic (X ⧸ B)]
    (hi : A.index = 3) (hj : B.index = 9) (hm : (A ⊓ B : Subgroup X).index = 9)
    (hu : classes X = 73) (hx : classes A = 51) (hy : classes B = 17) : False := by
  have hl : B ≤ A := by
    have hh := relIndex_mul_index (show A ⊓ B ≤ B from inf_le_right)
    rw [inf_relIndex_right,hm,hj] at hh
    exact relIndex_eq_one.mp (by omega)
  obtain ⟨a,ha⟩ := outside A (by omega)
  have he := square_transition B Nat.prime_three hj A hi hl ha
  have h := fixed_mod B (d := 2) Nat.prime_three (a := a) (pow_in B a (by rw [hj]; decide))
  change classes B % 3 = fixed B a % 3 at h
  omega

lemma order27_row (A B : Subgroup X) [A.Normal] [B.Normal]
    [IsCyclic (X ⧸ A)] [IsCyclic (X ⧸ B)]
    (hn : Nat.card X = 729) (hi : A.index = 3) (hj : B.index = 9)
    (hm : (A ⊓ B : Subgroup X).index = 27)
    (h : ((classes A = 67 ∨ classes A = 83) ∧ classes (A ⊓ B : Subgroup X) = 27) ∨
      classes A = 99 ∧ (classes X = 41 ∨ classes X = 233 ∨
        classes X = 73 ∧ classes B = 17 ∧ classes (A ⊓ B : Subgroup X) = 27)) : False := by
  rcases h with ⟨hx,hv⟩|⟨hx,hr⟩
  · have ha : Nat.card A = 243 := by rw [card_by_index A,hn,hi]
    have hL : Nat.card (A ⊓ B : Subgroup X) = 27 := by rw [card_by_index,hn,hm]
    have : IsMulCommutative (A ⊓ B : Subgroup X) := comm_of_classes (hv.trans hL.symm)
    have : IsMulCommutative (B.subgroupOf A) :=
      isMulCommutative_iff.mpr fun x y => Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : (A ⊓ B : Subgroup X) → X)
          (mul_comm' (⟨x.val.val,x.val.2,x.2⟩ : (A ⊓ B : Subgroup X))
            (⟨y.val.val,y.val.2,y.2⟩ : (A ⊓ B : Subgroup X)))))
    have := cyclic_restrict A B
    have he := relIndex_mul_index (show A ⊓ B ≤ A from inf_le_left)
    rw [inf_relIndex_left,hm,hi] at he
    exact cyclic_nine (B.subgroupOf A) ha (show B.relIndex A = 9 by omega) hx
  have hc : _root_.commutator X ≤ A ⊓ B :=
    le_inf (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
        (inferInstance : IsCyclic (X ⧸ A)).isMulCommutative)
      (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
        (inferInstance : IsCyclic (X ⧸ B)).isMulCommutative)
  exact center_row A B hn hi hj hm hx hc hr

lemma split_data {h i j m u x y v} (e : Evidence h (.split i j m u x y v)) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (A B : Subgroup G) (_ : A.Normal) (_ : B.Normal),
      IsCyclic (G ⧸ A) ∧ IsCyclic (G ⧸ B) ∧ Nat.card G = h ∧
      A.index = i ∧ B.index = j ∧ (A ⊓ B : Subgroup G).index = m ∧ classes G = u ∧
      classes A = x ∧ classes B = y ∧ classes (A ⊓ B : Subgroup G) = v := by
  cases e with
  | split G A B _ hn =>
    exact ⟨G,inferInstance,inferInstance,A,B,inferInstance,inferInstance,inferInstance,
      inferInstance,hn,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exclude263169 (z : Record) (hz : z ∈ (records263169.head (by decide)).2)
    (e : Evidence 729 z) : False := by
  have aux {m u x y v} (hh : Evidence 729 (.split 3 9 m u x y v))
      (hs : m = 9 ∧ u = 73 ∧ x = 51 ∧ y = 17 ∨ m = 27 ∧
        (((x = 67 ∨ x = 83) ∧ v = 27) ∨ x = 99 ∧
          (u = 41 ∨ u = 233 ∨ u = 73 ∧ y = 17 ∧ v = 27))) : False := by
    obtain ⟨G,i,f,A,B,nA,nB,cA,cB,hn,ha,hb,hm,hu,hx,hy,hv⟩ := split_data hh
    rcases hs with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,hs⟩
    · exact order9_row A B ha hb hm hu hx hy
    exact order27_row A B hn ha hb hm (by rwa [hu,hx,hy,hv])
  simp only [records263169,List.head_cons,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact aux e (by decide)

end Kourovka2052.Phase2
