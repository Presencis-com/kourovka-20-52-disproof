module

public import Kourovka2052.ClassProb

@[expose] public section

/-! Prime-power section bounds and checking that excluded arrows are absent. -/

namespace Kourovka2052.Phase2
open Subgroup

def Arrow (n k r p : ℕ) : Prop :=
  Nat.Prime r ∧ r ∣ n ∧ Nat.Prime p ∧ ∃ d : ℕ, 0 < d ∧ p^d ∣ n ∧
    r ∣ p^d - 1 ∧ k * r^2 * p^d ≤ n * (p^d + r^2 - 1)

def NoOut (n k p : ℕ) := ∀ s, ¬ Arrow n k p s
def NoIn (n k p : ℕ) := ∀ r, ¬ Arrow n k r p

lemma section_bound {G : Type*} [Group G] [Finite G] (L : Subgroup G)
    (N : Subgroup L) [N.Normal] {r t : ℕ}
    (h : classes (L ⧸ N) * r^2 * t ≤ Nat.card (L ⧸ N) * (t + r^2 - 1)) :
    classes G * r^2 * t ≤ Nat.card G * (t + r^2 - 1) := by
  calc
    _ ≤ (L.index * (Nat.card N * classes (L ⧸ N))) * r^2 * t := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((subgroup_mono L).trans (Nat.mul_le_mul_left _ (quotient_mono N))))
    _ = L.index * Nat.card N * (classes (L ⧸ N) * r^2 * t) := by ring
    _ ≤ L.index * Nat.card N * (Nat.card (L ⧸ N) * (t+r^2-1)) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [mul_assoc L.index, ← mul_assoc (Nat.card N), ← Subgroup.index_eq_card N,
      N.card_mul_index, ← mul_assoc, L.index_mul_card]

lemma hall_complement {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) [P.1.Normal] :
    ∃ H : Subgroup G, IsComplement' P.1 H ∧ Nat.card H = P.1.index := by
  obtain ⟨H,h⟩ := exists_right_complement'_of_coprime P.card_coprime_index
  exact ⟨H,h,h.symm.index_eq_card.symm⟩

noncomputable def isolated_equiv {G : Type*} [Group G] (P H : Subgroup G)
    [P.Normal] [H.Normal] (h : IsComplement' P H) :
    G ≃* P × H := by
  have hd := h.disjoint
  have hc (a : P) (b : H) : Commute a.val b.val :=
    commute_of_normal_of_disjoint P H inferInstance inferInstance hd _ _ a.property b.property
  let e : P × H →* G :=
    { toFun := fun z => z.1.val * z.2.val
      map_one' := one_mul _
      map_mul' := by
        intro x y
        change x.1.val * y.1.val * (x.2.val * y.2.val) =
          x.1.val * x.2.val * (y.1.val * y.2.val)
        rw [mul_assoc, ← mul_assoc y.1.val, (hc y.1 x.2).eq, mul_assoc, mul_assoc] }
  exact (MulEquiv.ofBijective e h).symm

lemma isolated_classes {G : Type*} [Group G] [Finite G] (P H : Subgroup G)
    [P.Normal] [H.Normal] (h : IsComplement' P H) :
    classes G = classes P * classes H :=
  (classes_equiv (isolated_equiv P H h)).trans (classes_prod P H)

def smallProduct : ℕ := 129150405245356758951128837939389870063162700601269812726926098829920304165120204220589959940818708176830946524771060295498039124201406810520856934647865088430953560875653428566985048570882677821329196481215292503014034401044680012107736697561649621856185162540641496254997701110

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma smallProduct_complete :
    ∀ p ∈ List.range 666, Nat.Prime p → p ∣ smallProduct := by decide +kernel

def checkPrime (p : ℕ) : Bool :=
  if p < 666 then decide (Nat.Prime p)
  else decide (p ≤ 442368 ∧ Nat.gcd p smallProduct = 1)

lemma checkPrime_sound {p : ℕ} (h : checkPrime p = true) : p.Prime := by
  unfold checkPrime at h
  split at h
  · exact of_decide_eq_true h
  next hp =>
    obtain ⟨he,hg⟩ := of_decide_eq_true h
    by_contra hn
    have hd := Nat.minFac_sq_le_self (show 0 < p by omega) hn
    have hlt : p.minFac < 666 := by nlinarith
    have hq := Nat.minFac_prime (show p ≠ 1 by omega)
    have hs := smallProduct_complete _ (List.mem_range.mpr hlt) hq
    exact hq.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.minFac_dvd p) hs)

def total : List Factor → ℕ
  | [] => 1
  | x :: xs => total xs * x.q

def divisors : List Factor → List ℕ
  | [] => [1]
  | x :: xs => extendDivs (divisors xs) x.p x.a

def factored (n : ℕ) (fs : List Factor) : Bool :=
  decide (0 < n ∧ total fs = n) && fs.all fun x =>
    checkPrime x.p && decide (0 < x.a ∧ x.q ∣ n ∧ ¬ x.p ^ (x.a+1) ∣ n)

lemma factor_real {n fs x} (hf : factored n fs = true) (hx : x ∈ fs) : Factor.Real x n := by
  obtain ⟨hn,hs⟩ := Bool.and_eq_true_iff.mp hf
  obtain ⟨hp,hd⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs x hx)
  obtain ⟨ha,hq,hq'⟩ := of_decide_eq_true hd
  have he := checkPrime_sound hp
  have ht := he.pow_dvd_iff_le_factorization (k := x.a) (of_decide_eq_true hn).1.ne'
  refine ⟨he,(dvd_pow_self _ ha.ne').trans hq,le_antisymm (ht.mp hq) ?_⟩
  exact Nat.le_of_lt_succ (lt_of_not_ge fun e =>
    hq' ((he.pow_dvd_iff_le_factorization (of_decide_eq_true hn).1.ne').mpr e))

lemma factor_mem {n fs p} (hf : factored n fs = true) (hp : Nat.Prime p) (hd : p ∣ n) :
    ∃ x ∈ fs, Factor.p x = p := by
  have he := (of_decide_eq_true (Bool.and_eq_true_iff.mp hf).1).2
  rw [← he] at hd
  have hs : ∀ x ∈ fs, Nat.Prime (Factor.p x) := fun x hx => (factor_real hf hx).1
  clear hf he
  induction fs with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons x xs ih =>
    rw [total] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · obtain ⟨y,hy,he⟩ := ih h (fun z hz => hs z (List.mem_cons_of_mem _ hz))
      exact ⟨y,List.mem_cons_of_mem _ hy,he⟩
    exact ⟨x,List.mem_cons_self,(Nat.prime_eq_prime_of_dvd_pow hp (hs x List.mem_cons_self) h).symm⟩

lemma divisor_cover {n fs} (hf : factored n fs = true) : Covers (divisors fs) n := by
  have hs : ∀ x ∈ fs, Nat.Prime (Factor.p x) := fun x hx => (factor_real hf hx).1
  rw [← (of_decide_eq_true (Bool.and_eq_true_iff.mp hf).1).2]
  clear hf
  induction fs with
  | nil =>
    intro d hd
    rw [Nat.dvd_one.mp hd]
    exact List.mem_cons_self
  | cons x xs ih =>
    exact coverMore (ih fun y hy => hs y (List.mem_cons_of_mem _ hy)) (hs x List.mem_cons_self)

def excludes (n k r : ℕ) (x : Factor) : Bool :=
  (List.range x.a).all fun i =>
    let t := x.p^(i+1)
    decide (r ∣ t-1 → n*(t+r^2-1) < k*r^2*t)

def quiet (n k p : ℕ) (fs : List Factor) := fs.all (excludes n k p)
def untouched (n k : ℕ) (x : Factor) (fs : List Factor) :=
  fs.all fun y => excludes n k y.p x

lemma excludes_sound {n k r x} (hx : Factor.Real x n) (hn : n ≠ 0)
    (he : excludes n k r x = true) : ¬ Arrow n k r x.p := by
  rintro ⟨_,_,hp,d,hd,ht,hr,hb⟩
  have hle : d ≤ x.a := hx.2.2.symm ▸ (hp.pow_dvd_iff_le_factorization hn).mp ht
  have h := List.all_eq_true.mp he (d-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hd] at h
  exact hb.not_gt (of_decide_eq_true h hr)

lemma quiet_sound {n k p fs} (hf : factored n fs = true) (hq : quiet n k p fs = true) :
    NoOut n k p := by
  intro s h
  obtain ⟨d,hd,ht,_⟩ := h.2.2.2
  obtain ⟨x,hx,rfl⟩ := factor_mem hf h.2.2.1 ((dvd_pow_self s hd.ne').trans ht)
  exact excludes_sound (factor_real hf hx)
    (of_decide_eq_true (Bool.and_eq_true_iff.mp hf).1).1.ne' (List.all_eq_true.mp hq x hx) h

lemma untouched_sound {n k x fs} (hf : factored n fs = true) (hx : x ∈ fs)
    (hq : untouched n k x fs = true) : NoIn n k x.p := by
  intro r h
  obtain ⟨y,hy,rfl⟩ := factor_mem hf h.1 h.2.1
  exact excludes_sound (factor_real hf hx)
    (of_decide_eq_true (Bool.and_eq_true_iff.mp hf).1).1.ne' (List.all_eq_true.mp hq y hy) h

end Kourovka2052.Phase2
