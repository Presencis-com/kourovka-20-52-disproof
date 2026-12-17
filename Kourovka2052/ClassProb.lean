module

public import Kourovka2052.OddOrderSolvable442368

@[expose] public section

/-! Counting commuting pairs and reducing the order to one arithmetic progression. -/

namespace Kourovka2052.Phase2

open Subgroup

noncomputable abbrev classes (G : Type*) [Group G] := Nat.card (ConjClasses G)
abbrev Pairs (G : Type*) [Group G] := {z : G × G // Commute z.1 z.2}

variable {G H : Type*} [Group G] [Group H]

lemma classes_le (G : Type*) [Group G] [Finite G] : classes G ≤ Nat.card G :=
  Nat.card_le_card_of_surjective _ ConjClasses.mk_surjective

lemma classes_comm (G : Type*) [Group G] [IsMulCommutative G] :
    classes G = Nat.card G :=
  by
    have hi : Function.Injective (@ConjClasses.mk G _) := by
      intro a b he
      obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
      rw [IsMulCommutative.is_comm.comm g a, mul_assoc, mul_inv_cancel, mul_one]
    exact (Nat.card_congr (Equiv.ofBijective ConjClasses.mk
      ⟨hi, ConjClasses.mk_surjective⟩)).symm

lemma classes_equiv (e : G ≃* H) [Finite G] [Finite H] : classes G = classes H :=
  Nat.le_antisymm
    (Nat.card_le_card_of_surjective _ (ConjClasses.map_surjective
      (f := e.symm.toMonoidHom) e.symm.surjective))
    (Nat.card_le_card_of_surjective _ (ConjClasses.map_surjective
      (f := e.toMonoidHom) e.surjective))

lemma classes_prod (G H : Type*) [Group G] [Group H] [Finite G] [Finite H] :
    classes (G × H) = classes G * classes H := by
  have e : Pairs (G × H) ≃ Pairs G × Pairs H :=
    ⟨fun z => (⟨(z.val.1.1,z.val.2.1), congrArg Prod.fst z.property⟩,
               ⟨(z.val.1.2,z.val.2.2), congrArg Prod.snd z.property⟩),
     fun z => ⟨((z.1.val.1,z.2.val.1),(z.1.val.2,z.2.val.2)), Prod.ext z.1.2 z.2.2⟩,
     fun _ => rfl, fun _ => rfl⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := G × H))
  unfold classes
  rw [← card_comm_eq_card_conjClasses_mul_card, Nat.card_congr e, Nat.card_prod,
    Nat.card_prod, mul_mul_mul_comm (Nat.card (ConjClasses G))]
  exact congrArg₂ (· * ·) (card_comm_eq_card_conjClasses_mul_card G)
    (card_comm_eq_card_conjClasses_mul_card H)

lemma indicator_card {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ a : α, if p a then 1 else 0 : ℕ) = Nat.card {a // p a} := by
  rw [Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma centralizer_sum (G : Type*) [Group G] [Fintype G] :
    Nat.card G * classes G = ∑ x : G, Nat.card (centralizer ({x} : Set G)) := by
  classical
  unfold classes
  rw [mul_comm, ← card_comm_eq_card_conjClasses_mul_card,
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype Commute),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y =>
    show Commute x y ↔ y ∈ centralizer ({x} : Set G) from
      (show x * y = y * x ↔ _ from eq_comm.trans mem_centralizer_singleton_iff.symm))

variable [Finite G]

lemma quotient_mono (N : Subgroup G) [N.Normal] :
    classes G ≤ Nat.card N * classes (G ⧸ N) := by
  let f := QuotientGroup.mk' N
  let s : G ⧸ N → G := Function.surjInv (QuotientGroup.mk'_surjective N)
  have hs (x : G) : f (s (f x)) = f x := Function.surjInv_eq _ _
  let t (x : G) : N := ⟨(s (f x))⁻¹ * x, QuotientGroup.eq.mp (hs x)⟩
  have ht (x y : G) (e : f x = f y) (d : t x = t y) : x = y := by
    have he := congrArg Subtype.val d
    change (s (f x))⁻¹ * x = (s (f y))⁻¹ * y at he
    rw [e] at he
    exact mul_left_cancel he
  let i (z : Pairs G) : Pairs (G ⧸ N) × N × N :=
    (⟨(f z.val.1, f z.val.2), z.2.map f⟩, t z.val.1, t z.val.2)
  have hi : Function.Injective i := by
    intro x y h
    have e := congrArg (fun w : Pairs (G ⧸ N) × N × N => w.1.val) h
    exact Subtype.ext (Prod.ext
      (ht _ _ (congrArg Prod.fst e) (congrArg (fun w => w.2.1) h))
      (ht _ _ (congrArg Prod.snd e) (congrArg (fun w => w.2.2) h)))
  have h := Nat.card_le_card_of_injective i hi
  unfold Pairs at h
  rw [Nat.card_prod, Nat.card_prod, card_comm_eq_card_conjClasses_mul_card,
    card_comm_eq_card_conjClasses_mul_card] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := G))
  refine h.trans_eq ?_
  rw [← N.index_mul_card, index]
  unfold classes
  ring

lemma restrict_card (L C : Subgroup G) :
    Nat.card C ≤ L.index * Nat.card (C.subgroupOf L) := by
  have hl : L.relIndex C ≤ L.index := by
    have h : L.relIndex ⊤ ≠ 0 := by rw [relIndex_top_right]; exact L.index_ne_zero_of_finite
    exact (relIndex_le_of_le_right le_top h).trans_eq (relIndex_top_right L)
  have he : Nat.card (L.subgroupOf C) = Nat.card (C.subgroupOf L) := by
    rw [← card_subtype C, ← card_subtype L (C.subgroupOf L), subgroupOf_map_subtype,
      subgroupOf_map_subtype, inf_comm]
  calc
    _ = L.relIndex C * Nat.card (L.subgroupOf C) := (L.subgroupOf C).index_mul_card.symm
    _ ≤ _ := by rw [he]; exact Nat.mul_le_mul_right _ hl

lemma subgroup_mono (L : Subgroup G) : classes G ≤ L.index * classes L := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite L
  let C (x : G) := centralizer ({x} : Set G)
  have swap : (∑ x : G, Nat.card ((C x).subgroupOf L)) =
      ∑ y : L, Nat.card (C y) := by
    calc
      _ = ∑ x : G, ∑ y : L, if y.val * x = x * y.val then 1 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [indicator_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
          mem_centralizer_singleton_iff)
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [indicator_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
          eq_comm.trans mem_centralizer_singleton_iff.symm)
  have small (y : L) : (C y).subgroupOf L = centralizer ({y} : Set L) := by
    ext x
    change x.val ∈ centralizer ({y.val} : Set G) ↔ _
    simp only [mem_centralizer_singleton_iff, Commute, SemiconjBy]; rw [Subtype.ext_iff]; rfl
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := G))
  calc
    _ = ∑ x : G, Nat.card (C x) := centralizer_sum G
    _ ≤ ∑ x : G, L.index * Nat.card ((C x).subgroupOf L) :=
      Finset.sum_le_sum fun x _ => restrict_card L (C x)
    _ = L.index * ∑ y : L, Nat.card (C y) := by rw [← Finset.mul_sum, swap]
    _ ≤ L.index * ∑ y : L, L.index * Nat.card (centralizer ({y} : Set L)) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum fun y _ => by
        rw [← small]; exact restrict_card L (C y))
    _ = _ := by rw [← Finset.mul_sum, ← centralizer_sum, ← L.index_mul_card]; ring

def PrimeFloor (r n : ℕ) := ∀ p : ℕ, Nat.Prime p → p ∣ n → r ≤ p

lemma PrimeFloor.le {r d n : ℕ} (h : PrimeFloor r n) (hd : d ∣ n) (hd' : 1 < d) :
    r ≤ d := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd'.ne'
  exact (h p hp (hpd.trans hd)).trans (Nat.le_of_dvd (by omega) hpd)

lemma center_index {r : ℕ} (hr : PrimeFloor r (Nat.card G))
    (hn : ¬ IsMulCommutative G) : r ^ 2 ≤ (center G).index := by
  let z := (center G).index
  have h1 : 1 < z := by
    by_contra! h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic (G ⧸ center G) :=
      isCyclic_of_card_dvd_prime (p := 2) (show z ∣ 2 by
        have hz : 0 < z := Nat.pos_of_ne_zero (center G).index_ne_zero_of_finite
        rw [show z = 1 by omega]; exact one_dvd _)
    exact hn (isMulCommutative_of_isCyclic_quotient_center_self G)
  have hnp : ¬ Nat.Prime z := by
    intro hp
    have : Fact (Nat.Prime z) := ⟨hp⟩
    have : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card (p := z) rfl
    exact hn (isMulCommutative_of_isCyclic_quotient_center_self G)
  obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq h1).mp hnp
  have hz : a*b ∣ Nat.card G := by rw [e]; exact index_dvd_card _
  have ha' : 1 < a := by nlinarith
  have hb' : 1 < b := by nlinarith
  rw [sq]
  exact (Nat.mul_le_mul (hr.le ((dvd_mul_right a b).trans hz) ha')
    (hr.le ((dvd_mul_left b a).trans hz) hb')).trans_eq e

lemma center_mass {r : ℕ} (hr : PrimeFloor r (Nat.card G)) (hr' : 1 ≤ r) :
    r * classes G ≤ Nat.card G + (r-1) * Nat.card (center G) := by
  classical
  let _ := Fintype.ofFinite G
  have h (x : G) : r * Nat.card (centralizer ({x} : Set G)) ≤
      Nat.card G * (1 + (r-1) * (if x ∈ center G then 1 else 0)) := by
    by_cases hx : x ∈ center G
    · have he : centralizer ({x} : Set G) = ⊤ :=
        centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hx)
      rw [he, card_top, ite_eq_left hx, mul_one, show 1 + (r-1) = r by omega, mul_comm]
    have he : centralizer ({x} : Set G) ≠ ⊤ := fun e =>
      hx (centralizer_eq_top_iff_subset.mp e (Set.mem_singleton x))
    rw [ite_eq_right hx, mul_zero, add_zero, mul_one]
    exact (Nat.mul_le_mul_right _ (hr.le (index_dvd_card _) (one_lt_index_of_ne_top he))).trans_eq
      (index_mul_card _)
  have he := Finset.sum_le_sum (s := Finset.univ) fun x _ => h x
  rw [← Finset.mul_sum, ← centralizer_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
    ← Finset.mul_sum, indicator_card] at he
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := G))
  rw [mul_left_comm]
  exact he

lemma center_cap {r : ℕ} (hr : PrimeFloor r (Nat.card G)) (hr' : 1 ≤ r)
    (hn : ¬ IsMulCommutative G) :
    r ^ 3 * classes G ≤ Nat.card G * (r ^ 2 + r - 1) := by
  have hc : r^2 * Nat.card (center G) ≤ Nat.card G :=
    (Nat.mul_le_mul_right _ (center_index hr hn)).trans_eq (center G).index_mul_card
  have hh := center_mass hr hr'
  calc
    _ = r^2 * (r * classes G) := by ring
    _ ≤ r^2 * (Nat.card G + (r-1) * Nat.card (center G)) := Nat.mul_le_mul_left _ hh
    _ = Nat.card G * r^2 + (r-1) * (r^2 * Nat.card (center G)) := by ring
    _ ≤ Nat.card G * r^2 + (r-1) * Nat.card G := add_le_add le_rfl (Nat.mul_le_mul_left _ hc)
    _ = _ := by rw [Nat.add_sub_assoc hr']; ring

def rotate (z : Pairs G) : Pairs G :=
  ⟨(z.val.2,(z.val.1*z.val.2)⁻¹), (z.2.symm.mul_right (Commute.refl _)).inv_right⟩

omit [Finite G] in
lemma rotate_cube (z : Pairs G) : rotate (rotate (rotate z)) = z := by
  apply Subtype.ext
  apply Prod.ext <;> simp only [rotate] <;> group

lemma three_dvd (gap : Nat.card G = classes G + 262144) : 3 ∣ Nat.card G := by
  classical
  by_contra h
  let f : Function.End (Pairs G) := rotate
  have hf : f ^ 3 ^ 1 = 1 := by
    rw [pow_one, pow_succ, pow_succ, pow_one]
    exact funext rotate_cube
  let _ := Fintype.ofFinite (Pairs G)
  have ht : Nat.card (Function.fixedPoints f) = 1 := by
    let z : Pairs G := ⟨(1,1), Commute.refl _⟩
    have hz : f z = z := by apply Subtype.ext; simp [f,rotate,z]
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => ?_⟩, ⟨⟨z,hz⟩⟩⟩
    have uniq (a : Function.fixedPoints f) : a.val = z := by
      rcases a with ⟨⟨⟨x,y⟩,hx⟩,ha⟩
      have he : (y,(x*y)⁻¹) = (x,y) := congrArg Subtype.val (show f ⟨(x,y),hx⟩ = ⟨(x,y),hx⟩ from ha)
      obtain ⟨hxy,he⟩ := Prod.mk.inj he
      subst x
      have hp : y ^ 3 = 1 := by
        exact (show y ^ 3 = y * y * y by rw [pow_succ, pow_succ, pow_one]).trans (mul_eq_one_iff_inv_eq.mpr he)
      have ho := Nat.eq_one_of_dvd_coprimes (Nat.prime_three.coprime_iff_not_dvd.mpr h)
        (orderOf_dvd_of_pow_eq_one hp) (orderOf_dvd_natCard y)
      have hy : y = 1 := orderOf_eq_one_iff.mp ho
      subst y
      rfl
    exact Subtype.ext ((uniq a).trans (uniq b).symm)
  have hm := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) hf
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ht,
    show Nat.card (Pairs G) = classes G * Nat.card G from
      card_comm_eq_card_conjClasses_mul_card G] at hm
  change (classes G * Nat.card G) % 3 = 1 % 3 at hm
  rw [Nat.mul_mod] at hm
  have hcases : classes G % 3 = 0 ∨ classes G % 3 = 1 ∨ classes G % 3 = 2 := by omega
  rcases hcases with e|e|e <;> rw [e] at hm <;> omega

theorem progression (odd : Odd (Nat.card G)) (nc : ∃ a b : G, a*b ≠ b*a)
    (gap : Nat.card G = classes G + 262144) :
    ∃ i < 30037, Nat.card G = 262149 + 6*i ∧ Group.IsSolvable G := by
  have hr : PrimeFloor 3 (Nat.card G) := by
    intro p hp hd
    have := Nat.odd_iff.mp (Odd.of_dvd_nat odd hd)
    have := hp.two_le
    omega
  obtain ⟨a,b,hab⟩ := nc
  have cap := center_cap hr (by decide) (fun h => hab (h.is_comm.comm a b))
  have h3 := three_dvd gap
  have h1 : 0 < classes G := Nat.card_pos
  have h2 := Nat.odd_iff.mp odd
  have bound : Nat.card G ≤ 442368 := by omega
  exact ⟨(Nat.card G - 262149)/6, by omega, by omega,
    odd_order_solvable_le_442368 odd bound⟩

end Kourovka2052.Phase2
