module

public import Kourovka2052.PowerMap

@[expose] public section

/-! Odd coprime solvable subgroups on a plane are abelian. Work over the prime
field. In the last nontrivial derived group, two commuting conjugates have
equal trace and determinant one. They coincide or are inverses. -/

namespace Kourovka2052.Phase2.Plane
open Matrix Subgroup

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K
variable {K : Type*} [Field K]

lemma quadratic (X : Mat K) (hd : X.det = 1) :
    X*X + 1 = X.trace • X := by
  rw [det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,trace_fin_two] <;>
    first | ring1 | linear_combination -hd

def coords (X : Mat K) : Fin 3 → K := ![X 0 0 - X 1 1, X 0 1, X 1 0]

lemma commute_coords (X Y : Mat K) :
    X*Y = Y*X ↔ ∀ i j, coords X i * coords Y j = coords X j * coords Y i := by
  constructor
  · intro h
    have a := congrArg (fun M : Mat K => M 0 0) h
    have b := congrArg (fun M : Mat K => M 0 1) h
    have c := congrArg (fun M : Mat K => M 1 0) h
    simp only [Matrix.mul_apply,Fin.sum_univ_two] at a b c
    intro i j
    fin_cases i <;> fin_cases j <;> simp [coords] <;>
      first | linear_combination a | linear_combination -a | linear_combination b |
        linear_combination -b | linear_combination c | linear_combination -c
  intro h
  have a := h 1 2
  have b := h 0 1
  have c := h 0 2
  simp [coords] at a b c
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | linear_combination a | linear_combination -a | linear_combination b |
      linear_combination -b | linear_combination c | linear_combination -c

lemma centralizer_commutes {X Y Z : Mat K} (hd : X.det = 1) (hn : X*X ≠ 1)
    (hy : X*Y = Y*X) (hz : X*Z = Z*X) : Y*Z = Z*Y := by
  have hex : ∃ i, coords X i ≠ 0 := by
    by_contra! h
    have a := h 0
    have b := h 1
    have c := h 2
    simp [coords] at a b c
    have a' : X 0 0 = X 1 1 := sub_eq_zero.mp a
    simp [det_fin_two,a',b,c] at hd
    apply hn
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,a',b,c,hd]
  obtain ⟨k,hk⟩ := hex
  have y := (commute_coords _ _).mp hy
  have z := (commute_coords _ _).mp hz
  apply (commute_coords _ _).mpr
  intro i j
  apply mul_left_cancel₀ (pow_ne_zero 2 hk)
  calc
    _ = (coords X k * coords Y i)*(coords X k * coords Z j) := by ring
    _ = (coords X k * coords Y j)*(coords X k * coords Z i) := by
      rw [y k i,z k j,y k j,z k i]; ring
    _ = _ := by ring

lemma unipotent {p : ℕ} [Fact p.Prime] (X : Mat (ZMod p))
    (hd : X.det = 1) (hs : (X-1).det = 0) : X^p = 1 := by
  have ht : X.trace = 2 := by
    rw [trace_fin_two]
    rw [det_fin_two] at hd
    simp [det_fin_two] at hs
    linear_combination hd - hs
  have hc := quadratic X hd
  rw [ht,two_smul] at hc
  have hnil : (X-1)*X = X-1 := by
    rw [sub_mul,one_mul]
    exact sub_eq_sub_iff_add_eq_add.mpr hc
  have he (n : ℕ) : X^n = 1+n • (X-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih,add_mul,one_mul,smul_mul_assoc,hnil,add_smul,one_smul]
      abel
  have hz : p • (X-1) = 0 := by
    ext i j
    rw [Matrix.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Matrix.zero_apply]
  rw [he,hz,add_zero]

variable {I : Type*} [Group I] [Finite I] {p : ℕ} [Fact p.Prime]
  (ρ : I →* Mat (ZMod p))

omit [Finite I] in
lemma det_derived {a : I} (ha : a ∈ _root_.commutator I) : (ρ a).det = 1 := by
  let f : I →* (ZMod p)ˣ := (Matrix.detMonoidHom.comp ρ).toHomUnits
  have h : f a = 1 := Group.Abelianization.commutator_le_ker f ha
  exact congrArg Units.val h

omit [Finite I] in
lemma singular (inj : Function.Injective ρ) (hc : Nat.Coprime p (Nat.card I))
    {a b : I} (ha : a ∈ _root_.commutator I) (hb : b ∈ _root_.commutator I)
    (hs : (ρ a-ρ b).det = 0) : a = b := by
  let c := a*b⁻¹
  have hd := det_derived ρ (show c ∈ _root_.commutator I from mul_mem ha (inv_mem hb))
  have he : (ρ c-1).det = 0 := by
    have ht : ρ c - 1 = (ρ a-ρ b) * ρ b⁻¹ := by
      rw [sub_mul,← map_mul,← map_mul,mul_inv_cancel,map_one]
    rw [ht,det_mul,hs,zero_mul]
  have hp : c^p = 1 := inj (by rw [map_pow,map_one,unipotent _ hd he])
  have hz := Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_of_pow_eq_one hp) (orderOf_dvd_natCard c)
  exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hz)

omit [Finite I] in
lemma trace_inverse {a : I} (hd : (ρ a).det = 1) :
    ρ a + ρ a⁻¹ = (ρ a).trace • (1 : Mat (ZMod p)) := by
  have h := congrArg (· * ρ a⁻¹) (quadratic _ hd)
  rwa [add_mul,mul_assoc,one_mul,smul_mul_assoc,← map_mul ρ a a⁻¹,
    mul_inv_cancel,map_one,mul_one] at h

lemma conjugate_unique (inj : Function.Injective ρ) (hc : Nat.Coprime p (Nat.card I))
    (ho : Odd (Nat.card I)) {a b : I} (ha : a ∈ _root_.commutator I)
    (hb : b ∈ _root_.commutator I) (he : IsConj a b) (hcomm : a*b = b*a) : a = b := by
  have ht : (ρ a).trace = (ρ b).trace := by
    obtain ⟨g,rfl⟩ := isConj_iff.mp he
    rw [map_mul,map_mul,trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  have eq : ρ a + ρ a⁻¹ = ρ b + ρ b⁻¹ := by
    rw [trace_inverse ρ (det_derived ρ ha),trace_inverse ρ (det_derived ρ hb),ht]
  have hz : (ρ a - ρ b)*(ρ a - ρ b⁻¹) = 0 := by
    have h := congrArg (ρ a * ·) eq
    rw [mul_add,mul_add,← map_mul ρ a a⁻¹,mul_inv_cancel,map_one] at h
    have hab : ρ b * ρ a = ρ a * ρ b := by rw [← map_mul,← map_mul,hcomm]
    rw [sub_mul,mul_sub,mul_sub,hab,← map_mul ρ b b⁻¹,mul_inv_cancel,map_one]
    exact sub_eq_zero.mpr (sub_eq_sub_iff_add_eq_add.mpr h)
  have h := congrArg Matrix.det hz
  rw [det_mul,det_zero] at h
  rcases mul_eq_zero.mp h with h|h
  · exact singular ρ inj hc ha hb h
  have hab := singular ρ inj hc ha (inv_mem hb) h
  have hi : b = 1 := inv_class_odd ho (hab ▸ he.symm)
  rw [hab,hi,inv_one]

theorem image_commutes [Group.IsSolvable I] (inj : Function.Injective ρ)
    (hc : Nat.Coprime p (Nat.card I)) (ho : Odd (Nat.card I)) : IsMulCommutative I := by
  by_contra hn
  obtain ⟨n,hs⟩ := (inferInstance : Group.IsSolvable I).solvable
  have h1 : Subgroup.derivedSeries I 1 ≠ ⊥ := by
    intro e
    have ht : IsMulCommutative (⊤ : Subgroup I) := commutator_self_eq_bot_iff.mp e
    exact hn (isMulCommutative_iff.mpr fun x y =>
      congrArg Subtype.val (mul_comm' (⟨x,mem_top _⟩ : (⊤ : Subgroup I)) ⟨y,mem_top _⟩))
  have last : ∃ i, 1 ≤ i ∧ Subgroup.derivedSeries I i ≠ ⊥ ∧ Subgroup.derivedSeries I (i+1) = ⊥ := by
    have aux (m : ℕ) (h : Subgroup.derivedSeries I (m+1) = ⊥) :
        ∃ i, 1 ≤ i ∧ Subgroup.derivedSeries I i ≠ ⊥ ∧ Subgroup.derivedSeries I (i+1) = ⊥ := by
      induction m with
      | zero => exact (h1 h).elim
      | succ m ih =>
        by_cases he : Subgroup.derivedSeries I (m+1) = ⊥
        · exact ih he
        exact ⟨m+1,by omega,he,h⟩
    exact aux n (le_bot_iff.mp ((Subgroup.derivedSeries_antitone I (Nat.le_succ n)).trans hs.le))
  obtain ⟨i,hi,hd,hb⟩ := last
  let D := Subgroup.derivedSeries I i
  have hm : D ≤ _root_.commutator I := Subgroup.derivedSeries_antitone I hi
  have hab : IsMulCommutative D := commutator_self_eq_bot_iff.mp hb
  have : Nontrivial D := D.nontrivial_iff_ne_bot.mpr hd
  obtain ⟨x,hx⟩ := exists_ne (1 : D)
  let a : I := x.val
  have ha : a ∈ _root_.commutator I := hm x.2
  have hcent (g : I) : ρ a * ρ g = ρ g * ρ a := by
    have hg : g*a*g⁻¹ ∈ D := (Subgroup.derivedSeries_normal I i).conj_mem _ x.property _
    have he := conjugate_unique ρ inj hc ho ha (hm hg) (isConj_iff.mpr ⟨g,rfl⟩)
      (congrArg Subtype.val (mul_comm' x ⟨_,hg⟩))
    rw [← map_mul,← map_mul, mul_inv_eq_iff_eq_mul.mp he.symm]
  have hne : ρ a * ρ a ≠ 1 := by
    intro he
    have ht : a^2 = 1 := inj (by rw [sq,map_mul,he,map_one])
    have h2 : Nat.Coprime 2 (Nat.card I) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd =>
        (by have := Nat.odd_iff.mp ho; have := Nat.mod_eq_zero_of_dvd hd; omega))
    exact hx (Subtype.ext (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h2
      (orderOf_dvd_of_pow_eq_one ht) (orderOf_dvd_natCard a))))
  apply hn
  refine isMulCommutative_iff.mpr fun y z => inj ?_
  rw [map_mul,map_mul]
  exact centralizer_commutes (det_derived ρ ha) hne (hcent y) (hcent z)

end Kourovka2052.Phase2.Plane
