module

public import Kourovka2052.CosetMass
public import Kourovka2052.SmallExclusions

@[expose] public section

/-! The equality case of the center bound at order 243. -/

namespace Kourovka2052.Phase2
open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

lemma floor_power {p n : ℕ} (hp : Nat.Prime p) : PrimeFloor p (p^n) :=
  fun _ h d => (Nat.prime_eq_prime_of_dvd_pow h hp d).symm.le

lemma center243 (hn : Nat.card G = 243) (hk : classes G = 99) :
    Nat.card (center G) = 27 := by
  have hp : PrimeFloor 3 (Nat.card G) := by
    rw [hn]
    exact floor_power (n := 5) Nat.prime_three
  have hi := center_index hp (fun h => by have := classes_comm G; omega)
  have h := center_mass hp (by decide)
  have he := (Nat.mul_le_mul_right _ hi).trans_eq (center G).index_mul_card
  omega

lemma prime_step {p : ℕ} (hp : Nat.Prime p) (L : Subgroup G)
    (hn : PrimeFloor p (Nat.card G)) (hc : p^2*Nat.card L = Nat.card G)
    (K : Subgroup G) (hl : L ≤ K) {a : G} (ha : a ∉ L) (hak : a ∈ K) :
    K.index ≤ p := by
  have ht : 1 < L.relIndex K :=
    one_lt_index_of_ne_top fun e => ha (relIndex_eq_one.mp (index_eq_one.mpr e) hak)
  have he := hn.le ((relIndex_dvd_card L K).trans K.card_subgroup_dvd_card) ht
  have hj : L.index = p^2 := Nat.eq_of_mul_eq_mul_right Nat.card_pos
    (L.index_mul_card.trans hc.symm)
  have hs := relIndex_mul_index hl
  rw [hj,sq] at hs
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ he).trans_eq hs) hp.pos

lemma derived243 (hn : Nat.card G = 243) (hk : classes G = 99) :
    Nat.card (_root_.commutator G) = 3 ∧ _root_.commutator G ≤ center G := by
  have hz := center243 hn hk
  have hf : PrimeFloor 3 (Nat.card G) := by rw [hn]; exact floor_power (n := 5) Nat.prime_three
  have hi : (center G).index = 9 := by rw [index_eq_card_div,hn,hz]
  have hq : IsMulCommutative (G ⧸ center G) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hi
  have hd := Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hq
  have hne : ¬ IsMulCommutative G := fun h => by have := classes_comm G; omega
  obtain ⟨a,ha⟩ : ∃ a : G, a ∉ center G := by
    by_contra! h
    exact hne (center_eq_top_iff.mp (top_le_iff.mp fun x _ => h x))
  let d : G →* G := {
    toFun := fun x => ⁅x,a⁆
    map_one' := commutatorElement_one_left _
    map_mul' := by
      intro x y
      have hy := hd (commutator_mem_commutator (mem_top y) (mem_top a))
      rw [commutatorElement_mul_left_eq_conj_mul,mem_center_iff.mp hy x,mul_inv_cancel_right,
        ← mem_center_iff.mp hy] }
  have hc : center G ≤ d.ker := fun x hx =>
    commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hx a).symm
  have hcard : 3^2 * Nat.card (center G) = Nat.card G := by rw [hz,hn]; decide
  have hsmall := prime_step Nat.prime_three _ hf hcard d.ker hc ha
    (show ⁅a,a⁆ = 1 from commutatorElement_self _)
  rw [index_ker] at hsmall
  have hD : d.range ≤ center G := by
    rintro _ ⟨x,rfl⟩
    exact hd (commutator_mem_commutator (mem_top x) (mem_top a))
  have : d.range.Normal := normal_of_le_center hD
  let π := QuotientGroup.mk' d.range
  let K := (center (G ⧸ d.range)).comap π
  have hl : center G ≤ K := fun _ hx => map_center_le_center
    (QuotientGroup.mk'_surjective d.range) (mem_map_of_mem π hx)
  have hak : a ∈ K := by
    apply mem_center_iff.mpr
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective d.range y
    rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (show ⁅x,a⁆ ∈ d.range from ⟨x,rfl⟩)
  have hl' := prime_step Nat.prime_three _ hf hcard K hl ha hak
  change ((center (G ⧸ d.range)).comap π).index ≤ 3 at hl'
  rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective d.range)] at hl'
  have qab : IsMulCommutative (G ⧸ d.range) := by
    by_contra hn'
    have hfl : PrimeFloor 3 (Nat.card (G ⧸ d.range)) :=
      fun _ hh he => hf _ hh (he.trans d.range.index_dvd_card)
    have := center_index hfl hn'
    omega
  have hu := Nat.le_of_dvd Nat.card_pos (card_dvd_of_le
    (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp qab))
  have hgt := (_root_.commutator G).one_lt_card_iff_ne_bot.mpr (mt (commutator_eq_bot_iff G).mp hne)
  have hlo := hf.le (_root_.commutator G).card_subgroup_dvd_card hgt
  exact ⟨by omega,hd⟩

lemma central_of_three {p n : ℕ} (hp : Nat.Prime p) (hn : Nat.card G = p^n)
    (L : Subgroup G) [L.Normal] (hl : Nat.card L = p) : L ≤ center G := by
  have : Fact p.Prime := ⟨hp⟩
  have h := autoWeight (p := p) (a := 1) (D := L) (by rw [hl,pow_one])
  let f : G →* MulAut L := MulAut.conjNormal
  have hf : Nat.card f.range = 1 := by
    have hd := (card_map_dvd (⊤ : Subgroup G) f)
    rw [Subgroup.map_top,card_top,hn] at hd
    have hw : Nat.card f.range ∣ p-1 := by
      simpa only [weight,strip,pow_zero,pow_one,mul_one] using
        f.range.card_subgroup_dvd_card.trans h
    exact Nat.eq_one_of_dvd_coprimes ((hp.coprime_iff_not_dvd.mpr (by
      intro hd'
      have hp1 := hp.one_lt
      have := Nat.le_of_dvd (by omega : 0 < p-1) hd'
      omega)).pow_left n) hd hw
  rw [← index_ker] at hf
  intro x hx
  apply mem_center_iff.mpr
  intro y
  have he : f y = 1 := show y ∈ f.ker from (index_eq_one.mp hf).symm ▸ mem_top _
  exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val
    (DFunLike.congr_fun he (⟨x,hx⟩ : L)))

end Kourovka2052.Phase2
