module

public import Kourovka2052.Soluble

@[expose] public section

/-! The simple group, the index floor, and the local order restrictions. -/

namespace Kourovka2052
open Subgroup MulAction
open scoped Pointwise

class Minimal (G : Type*) [Group G] : Prop extends IsSimpleGroup G where
  bad : ¬ Group.IsSolvable G
  sub : ∀ H : Subgroup G, H ≠ ⊤ → Group.IsSolvable H
  odd : Nat.card G % 2 = 1

noncomputable def counts (G : Type*) [Group G] (p : ℕ) := Nat.card (Sylow p G)

variable {G : Type*} [Group G] [Finite G] {p : ℕ} {x : Factor}

lemma sylowSize (hx : x.Real (Nat.card G)) (P : Sylow x.p G) : Nat.card P = x.q := by
  have : Fact x.p.Prime := ⟨hx.1⟩
  rw [P.card_eq_multiplicity, Factor.q, hx.2.2]

lemma smallAbelian (hx : x.Real (Nat.card G)) (P : Sylow x.p G) (ha : x.a ≤ 2) :
    IsMulCommutative P := by
  have : Fact x.p.Prime := ⟨hx.1⟩
  have h := sylowSize hx P
  have hpos := hx.pos Nat.card_pos.ne'
  unfold Factor.q at h
  rcases show x.a = 1 ∨ x.a = 2 by omega with e | e
  · rw [e, pow_one] at h
    exact (isCyclic_of_prime_card h).isMulCommutative
  rw [e] at h
  exact IsPGroup.isMulCommutative_of_card_eq_prime_sq h

lemma normSize [Fact p.Prime] (P : Sylow p G) :
    Nat.card (normalizer (P : Set G)) = Nat.card G / counts G p := by
  rw [counts, P.card_eq_index_normalizer]
  let N := normalizer (P : Set G)
  exact (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero N.index_ne_zero_of_finite)
    N.card_mul_index.symm).symm

omit [Finite G] in
lemma extendSylow (H : Subgroup G) (p : ℕ) :
    ∃ f : Sylow p H → Sylow p G, Function.Injective f ∧
      ∀ R, (f R).1.comap H.subtype = R.1 := by
  choose f hf using fun R : Sylow p H => R.exists_comap_subtype_eq
  refine ⟨f, ?_, hf⟩
  intro R S e
  exact Sylow.ext (by rw [← hf R, ← hf S, e])

lemma fullInside (hx : x.Real (Nat.card G)) {H : Subgroup G} (h : x.q ∣ Nat.card H)
    {R : Sylow x.p H} {P : Sylow x.p G} (he : P.1.comap H.subtype = R.1) :
    P.1 ≤ H := by
  have : Fact x.p.Prime := ⟨hx.1⟩
  have he' : R.1.map H.subtype ≤ P.1 := map_le_iff_le_comap.mpr he.ge
  have eq := eq_of_le_of_card_ge he' (by
    rw [card_subtype, sylowSize hx P]
    exact Nat.le_of_dvd Nat.card_pos (R.pow_dvd_card_of_pow_dvd_card (n := x.a) h))
  rw [← eq]
  exact map_subtype_le _

lemma existsInside (hx : x.Real (Nat.card G)) {H : Subgroup G} (h : x.q ∣ Nat.card H) :
    ∃ P : Sylow x.p G, P.1 ≤ H := by
  let R : Sylow x.p H := default
  obtain ⟨P, he⟩ := R.exists_comap_subtype_eq
  exact ⟨P, fullInside hx h he⟩

lemma localNormalizer [Fact p.Prime] {H : Subgroup G} (P : Sylow p G) (he : P.1 ≤ H) :
    Nat.card H / counts H p = Nat.card (normalizer (P : Set G) ⊓ H : Subgroup G) := by
  rw [← normSize (P.subtype he), ← (P.subtype he).coe_coe, P.coe_subtype,
    ← subgroupOf_normalizer_eq he, ← card_subtype H, subgroupOf_map_subtype, P.coe_coe]

variable [Minimal G]

omit [Finite G] in
lemma coreTrivial {H : Subgroup G} (h : H ≠ ⊤) : H.normalCore = ⊥ :=
  H.normalCore_normal.eq_bot_or_eq_top.resolve_right
    fun e => h (top_le_iff.mp (e.ge.trans H.normalCore_le))

lemma pProper [Fact p.Prime] {D : Subgroup G} (hd : IsPGroup p D) : D ≠ ⊤ := by
  intro h
  have hG := hd.of_surjective D.subtype (MonoidHom.range_eq_top.mp (D.range_subtype.trans h))
  have := hG.isNilpotent
  exact Minimal.bad (G := G) inferInstance

lemma normProper [Fact p.Prime] {D : Subgroup G} (hd : IsPGroup p D) (hne : D ≠ ⊥) :
    normalizer (D : Set G) ≠ ⊤ := fun e =>
  pProper hd ((normalizer_eq_top_iff.mp e).eq_bot_or_eq_top.resolve_left hne)

lemma many (hx : x.Real (Nat.card G)) : 1 < counts G x.p := by
  have : Fact x.p.Prime := ⟨hx.1⟩
  let P : Sylow x.p G := default
  rw [counts, P.card_eq_index_normalizer]
  exact one_lt_index_of_ne_top (normProper P.isPGroup (P.ne_bot_of_dvd_card hx.2.1))

lemma indexFloor {H : Subgroup G} (h : H ≠ ⊤) (hx : x.Real (Nat.card G)) :
    x.floor ≤ H.index := by
  have hf : Nat.card G ∣ H.index.factorial := by
    rw [← index_bot (G := G), ← coreTrivial h, normalCore_eq_ker, index_ker,
      index_eq_card, ← Nat.card_perm]
    exact card_subgroup_dvd_card (toPermHom G (G ⧸ H)).range
  have hp := hx.1
  unfold Factor.floor
  split
  · exact hp.dvd_factorial.mp (hx.2.1.trans hf)
  next hn =>
    have ha := hx.pos Nat.card_pos.ne'
    have h2 : x.p ^ 2 ∣ H.index.factorial :=
      (pow_dvd_pow x.p (show 2 ≤ x.a by omega)).trans (hx.dvd.trans hf)
    by_contra! ht
    have hl : Nat.log x.p H.index < 2 :=
      (Nat.log_lt_iff_lt_pow hp.one_lt H.index_ne_zero_of_finite).mpr
        (ht.trans_le (by nlinarith [hp.two_le]))
    rw [hp.pow_dvd_factorial_iff hl, show Finset.Ico (1 : ℕ) 2 = {1} by decide,
      Finset.sum_singleton, pow_one] at h2
    exact ht.not_ge ((Nat.le_div_iff_mul_le hp.pos).mp h2)

lemma validCount (hx : x.Real (Nat.card G)) {H : Subgroup G} (h : H ≠ ⊤) :
    basicCount x.p (Nat.card H) (counts H x.p) := by
  have : Fact x.p.Prime := ⟨hx.1⟩
  have := Minimal.sub H h
  have h2 : x.p ≠ 2 := by
    intro e
    have hd := hx.2.1
    rw [e] at hd
    exact zero_ne_one ((Nat.mod_eq_zero_of_dvd hd).symm.trans (Minimal.odd (G := G)))
  exact ⟨count_dvd H x.p, mod_count H x.p,
    forbiddenCounts x.p _ hx.1 h2 (mod_count H x.p) (fun hv => solubleDivisor hv)⟩

lemma validFull (hx : x.Real (Nat.card G)) {H : Subgroup G} (h : H ≠ ⊤)
    (hd : x.q ∣ Nat.card H) :
    fullCount (Nat.card G) (counts G) x (Nat.card H) (counts H x.p) := by
  have : Fact x.p.Prime := ⟨hx.1⟩
  obtain ⟨P, hP⟩ := existsInside hx hd
  refine ⟨validCount hx h, ?_, ?_⟩
  · obtain ⟨f, hi, he⟩ := extendSylow H x.p
    by_contra! hle
    have hs := (hi.bijective_of_nat_card_le hle).surjective
    have hall (Q : Sylow x.p G) : Q.1 ≤ H := by
      obtain ⟨R, rfl⟩ := hs Q
      exact fullInside hx hd (he R)
    have hc : P.1 ≤ H.normalCore := by
      intro a ha g
      exact hall (g • P) (show MulAut.conj g a ∈ (g • P : Sylow x.p G).1 from
        ⟨a, ha, rfl⟩)
    rw [coreTrivial h] at hc
    exact P.ne_bot_of_dvd_card hx.2.1 (le_bot_iff.mp hc)
  rw [localNormalizer P hP, ← normSize P]
  exact card_dvd_of_le inf_le_left

lemma validLocal {H : Subgroup G} (h : H ≠ ⊤) :
    localOrder (Nat.card G) (counts G) (Nat.card H) := by
  refine ⟨H.card_subgroup_dvd_card, fun x hx => ⟨?_, fun hd => ⟨_, validFull hx h hd⟩⟩⟩
  exact (Nat.mul_le_mul_left _ (indexFloor h hx)).trans_eq H.card_mul_index

end Kourovka2052
