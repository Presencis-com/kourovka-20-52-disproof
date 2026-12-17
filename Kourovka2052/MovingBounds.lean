module

public import Kourovka2052.ChiefLayer

@[expose] public section

/-! Small arithmetic certificates for the two possible orders of the moving factors. -/

namespace Kourovka2052.Phase2
open Subgroup

structure Direction where
  s : ℕ
  d : ℕ
  r : ℕ
  e : ℕ
  n : ℕ
  k : ℕ

namespace Direction
variable (w : Direction)
def fs : List Factor := [⟨w.s,w.d⟩,⟨w.r,w.e⟩]

def Good : Prop :=
  factored w.n w.fs = true ∧ w.r ≠ w.s ∧
    ∀ i ∈ List.range w.d, w.s^(i+1) % w.r = 1 →
      (∀ t ∈ divisors w.fs, t ∣ weight w.s (i+1) →
        ((t % w.s = 1 → t = 1 ∨ 121 ∣ t) ∧
        (1 < t → ¬w.s ∣ t → t = w.r ∨ 121 ∣ t))) ∧
      (121 ∣ w.n → 121 ∣ weight w.s (i+1) → w.s^(i+1) = 243 ∧ ¬11^3 ∣ w.n ∧
        w.n*(243+(121^2-1)*1) < w.k*(243*121)*121) ∧
      (∀ j ∈ List.range (i+1), w.s^j % w.r = 1 → j = 0) ∧
      ∀ j ∈ List.range w.e, w.s ∣ w.r^(j+1)-1 →
        w.n*(w.s^(i+1)+w.r^2-1)*(w.r^(j+1)+w.s^2-1) <
          w.k*w.r^2*w.s^(i+1)*w.s^2*w.r^(j+1)

instance goodDec : Decidable w.Good := by unfold Good; infer_instance

lemma sReal (h : w.Good) : Factor.Real ⟨w.s,w.d⟩ w.n := factor_real h.1 (by simp [fs])
lemma rReal (h : w.Good) : Factor.Real ⟨w.r,w.e⟩ w.n := factor_real h.1 (by simp [fs])
lemma pos (h : w.Good) : 0 < w.n := (of_decide_eq_true (Bool.and_eq_true_iff.mp h.1).1).1

lemma support (h : w.Good) {p} (hp : Nat.Prime p) (hd : p ∣ w.n) : p = w.s ∨ p = w.r := by
  obtain ⟨x,hx,rfl⟩ := factor_mem h.1 hp hd
  simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

lemma degree {x : Factor} (h : w.Good) (hx : x.Real w.n) {j} (hd : x.p^j ∣ w.n) :
    j ≤ x.a := hx.2.2.symm ▸ (hx.1.pow_dvd_iff_le_factorization (w.pos h).ne').mp hd

lemma opposite (h : w.Good) {i : ℕ} (hi : i ∈ List.range w.d)
    (hm : w.s^(i+1) % w.r = 1) {u v : ℕ} (hu : u ∣ w.n)
    (hh : w.k*w.r^2*w.s^(i+1)*u ≤ w.n*(w.s^(i+1)+w.r^2-1)*v) (hu' : 0 < u) :
    NoOut u v w.s := by
  rintro p ⟨_,_,hp,j,hj,hd,he,hb⟩
  rcases w.support h hp ((dvd_pow_self _ hj.ne').trans (hd.trans hu)) with hps|hpr
  · subst p
    have ha : 1 < w.s^j := one_lt_pow₀ hp.one_lt hj.ne'
    have he' := dvd_pow_self w.s hj.ne'
    have h1 := Nat.dvd_sub he' he
    rw [show w.s^j-(w.s^j-1) = 1 by omega] at h1
    exact hp.not_dvd_one h1
  subst p
  have hj' : j ≤ w.e := w.degree h (w.rReal h) (hd.trans hu)
  have hc := (h.2.2 i hi hm).2.2.2 (j-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hj] at hc
  have lt := Nat.mul_lt_mul_of_pos_right (hc he) hu'
  nlinarith only [lt,Nat.mul_le_mul_right (w.s^2*w.r^j) hh,
    Nat.mul_le_mul_left (w.n*(w.s^(i+1)+w.r^2-1)) hb]

lemma good11 : Good ⟨3,7,11,2,264627,2483⟩ := by decide +kernel
lemma good11rev : Good ⟨11,2,3,7,264627,2483⟩ := by decide +kernel
lemma good5 : Good ⟨3,7,5,3,273375,11231⟩ := by decide +kernel
lemma good5rev : Good ⟨5,3,3,7,273375,11231⟩ := by decide +kernel

end Direction

variable {G : Type} [Group G] [Finite G]

lemma full121_section (V : Subgroup G) [V.Normal] (hv : Nat.card V = 243)
    (hd : 121 ∣ (centralizer (V : Set G)).index) (hn : ¬11^3 ∣ Nat.card G) :
    classes G * (243*121)*121 ≤ Nat.card G*(243+(121^2-1)*1) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let C := centralizer (V : Set G)
  let P : Sylow 11 G := default
  have hp : Nat.card P = 121 := sylowSize (factor_at (p := 11) (a := 2) (by decide)
    (by decide) (hd.trans C.index_dvd_card) hn) P
  have htr : ∀ a ∈ P.1, a ∈ C → a = 1 := by
    have hh : ¬ 11 ∣ Nat.card C := by
      intro h
      exact hn ((mul_dvd_mul hd h).trans (dvd_of_eq C.index_mul_card))
    have hdis : Disjoint P.1 C := disjoint_of_coprime_natCard (by
      rw [hp]; exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11) |>.mpr hh).pow_left 2)
    exact fun a ha hc => mem_bot.mp (hdis.le_bot (show a ∈ P.1 ⊓ C from ⟨ha,hc⟩))
  let U := P.1 ⊔ V
  have hpu : P.1 ≤ U := le_sup_left
  have hvu : V ≤ U := le_sup_right
  let N := V.subgroupOf U
  let S := P.1.subgroupOf U
  have hc : Nat.card N = 243 := (Nat.card_congr (subgroupOfEquivOfLe hvu).toEquiv).trans hv
  have hs : Nat.card S = 121 := (Nat.card_congr (subgroupOfEquivOfLe hpu).toEquiv).trans hp
  have hu : Nat.card U = 243*121 := by
    have h := rel_card V U
    have hr : V.relIndex U = V.relIndex P.1 := relIndex_sup_right _ _
    have hdis : Disjoint P.1 V := disjoint_of_coprime_natCard (by rw [hp,hv]; decide)
    have he := rel_card V P.1
    rw [disjoint_iff.mp hdis,card_bot,mul_one,hp] at he
    rw [h,hr,← he,inf_eq_right.mpr hvu,hv,mul_comm]
  have he : IsComplement' N S := isComplement'_of_coprime
    (by rw [hc,hs,hu]) (by rw [hc,hs]; decide)
  have hf (a : S) (ha : a ≠ 1) : fixed N a.val ≤ 1 := by
    have hne : a ∉ actorKernel N S := by
      intro hh
      apply ha
      refine Subtype.ext (Subtype.ext (htr a.val.val a.2 ?_))
      intro x hx
      exact congrArg Subtype.val ((show a.val ∈ centralizer (N : Set U) from hh)
        (⟨x,hvu hx⟩ : U) hx)
    obtain ⟨D,hlt,hm,hf⟩ := actor_fixed N S (by decide : Nat.Prime 11) (e := 2)
      hs (by rw [hc]; decide) a hne
    have hh := div243 (D.card_subgroup_dvd_card.trans (dvd_of_eq hc))
    change Nat.card N % 11 = Nat.card D % 11 at hm
    exact (hf.le.trans (classes_le D)).trans (by omega)
  have hb := full_actor_bound N S he hf
  rw [hs] at hb
  have ht := (classes_le N).trans_eq hc
  have h1 := Nat.mul_le_mul_left U.index (show 121*classes U ≤ 243+(121^2-1)*1 by omega)
  have h2 := subgroup_mono U
  rw [← U.index_mul_card,hu]
  nlinarith

end Kourovka2052.Phase2
