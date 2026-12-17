module

public import Kourovka2052.MovingBounds

@[expose] public section

/-! Descent to the first layer where a Sylow subgroup becomes normal.
The other Sylow subgroup remains nonnormal in the centralizer quotient. -/

namespace Kourovka2052.Phase2
open Subgroup

variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G]

lemma moving_layer (w : Direction) (h : w.Good)
    (hn : Nat.card G ∣ w.n) (hk : w.k * Nat.card G ≤ w.n * classes G)
    (V : Subgroup G) [V.Normal] [IsMulCommutative V] (hv : MinimalLayer V)
    (hp : IsPGroup w.s V) (hnr : ¬NormalAt w.r G) (hns : ¬NormalAt w.s G)
    (hnq : NormalAt w.r (G ⧸ V)) : False := by
  have hs : w.s.Prime := (w.sReal h).1
  have hr : w.r.Prime := (w.rReal h).1
  have : Fact w.s.Prime := ⟨hs⟩
  have : Fact w.r.Prime := ⟨hr⟩
  let P : Sylow w.r G := default
  let M := centralizer (V : Set G)
  have hmove : ¬P.1 ≤ M := actor_moves V hr hnq hnr P
  have hmod := layer_congruence V P.1 V hv hr P.isPGroup V.le_centralizer
    (lifted_normal V _ hr P rfl hnq) hmove
  obtain ⟨i,hi⟩ := IsPGroup.iff_card.mp hp
  have hv1 : 1 < Nat.card V := V.one_lt_card_iff_ne_bot.mpr hv.1
  cases i with
  | zero => rw [hi,pow_zero] at hv1; omega
  | succ i =>
    have hil : i ∈ List.range w.d := List.mem_range.mpr
      (w.degree h (w.sReal h) (hi.symm.dvd.trans (V.card_subgroup_dvd_card.trans hn)))
    rw [hi] at hmod
    obtain ⟨sizes,large,least,ub⟩ := h.2.2 i hil hmod
    have hweight : M.index ∣ weight w.s (i+1) := by
      have ht := (actor_dvd V ⊤ hs hi).trans (Nat.gcd_dvd_right _ _)
      change M.relIndex ⊤ ∣ _ at ht
      rwa [relIndex_top_right] at ht
    have hmd := M.index_dvd_card.trans hn
    have h121 : ¬121 ∣ M.index := by
      intro he
      obtain ⟨hq,h3,hl⟩ := large (he.trans hmd) (he.trans hweight)
      have hb := full121_section V (hi.trans hq) he (fun ht => h3 (ht.trans hn))
      have hlt := Nat.mul_lt_mul_of_pos_right hl (Nat.card_pos (α := G))
      nlinarith only [hlt,Nat.mul_le_mul_left w.n hb,Nat.mul_le_mul_right ((243*121)*121) hk]
    have hm1 : NormalAt w.s (G ⧸ M) := by
      have hd : Nat.card (Sylow w.s (G ⧸ M)) ∣ M.index := count_dvd _ _
      exact ((sizes _ (divisor_cover h.1 _ (hd.trans hmd)) (hd.trans hweight)).1
        (mod_count _ _)).resolve_right (fun he => h121 (he.trans hd))
    have hs' := no_normal_image V hv hs (by rw [hi]; exact dvd_pow_self _ (Nat.succ_ne_zero _)) hm1
    have hm : M.index = w.r := ((sizes _ (divisor_cover h.1 _ hmd) hweight).2
      (one_lt_index_of_ne_top fun e => hmove (e.symm ▸ le_top)) hs').resolve_right h121
    have free (a : G) (ha : a ∉ M) : innerCent V a = 1 := by
      have hh := move_mod V hr (a := a) (pow_in M a (dvd_of_eq hm))
      let C := (centralizer ({a} : Set G)).subgroupOf V
      have hlt : Nat.card C < Nat.card V := by
        rw [← card_top (G := V)]
        refine card_lt_of_lt (lt_top_iff_ne_top.mpr fun e => ha ?_)
        intro x hx
        exact mem_centralizer_singleton_iff.mp (show (⟨x,hx⟩ : V) ∈ C from e.symm ▸ mem_top _)
      obtain ⟨j,hj⟩ := IsPGroup.iff_card.mp (hp.to_subgroup C)
      rw [hi,hj] at hlt
      have hlt' := (Nat.pow_lt_pow_iff_right hs.one_lt).mp hlt
      change Nat.card V % w.r = Nat.card C % w.r at hh
      rw [hi,hj,hmod] at hh
      change Nat.card C = 1
      rw [hj,least j (List.mem_range.mpr hlt') hh.symm,pow_zero]
    let D := V.subgroupOf M
    have hd : Nat.card D = Nat.card V :=
      Nat.card_congr (subgroupOfEquivOfLe V.le_centralizer).toEquiv
    have hsD : IsPGroup w.s D := IsPGroup.of_card (hd.trans hi)
    have hprod : Nat.card G = w.r * (Nat.card V * Nat.card (M ⧸ D)) := by
      rw [← D.index_eq_card,← hd,D.card_mul_index,← hm,M.index_mul_card]
    have hd' : Nat.card (M ⧸ D) ∣ w.n :=
      D.index_dvd_card.trans (M.card_subgroup_dvd_card.trans hn)
    have step := affine_step V hr hm free
    change w.r * classes G ≤ (Nat.card V + w.r^2-1)*classes (M ⧸ D) at step
    have hq : NoOut (Nat.card (M ⧸ D)) (classes (M ⧸ D)) w.s := by
      refine w.opposite h hil hmod hd' ?_ Nat.card_pos
      rw [← hi]
      rw [hprod] at hk
      nlinarith only [Nat.mul_le_mul_left w.r hk,Nat.mul_le_mul_left w.n step]
    have hnD := (normalAt_iff hs (default : Sylow w.s (M ⧸ D))).mpr
      (no_out_normal _ _ rfl _ hs hq _)
    exact hns (normal_from_hall hs M hs' (normal_lift hs D hsD hnD))

theorem one_normal (w v : Direction) (h : w.Good) (h' : v.Good)
    (er : w.r = v.s) (es : w.s = v.r) (en : w.n = v.n) (ek : w.k = v.k)
    (hn : Nat.card G ∣ w.n) (hk : w.k * Nat.card G ≤ w.n * classes G) :
    NormalAt w.s G ∨ NormalAt w.r G := by
  suffices ∀ m, ∀ (X : Type) [Group X] [Finite X] [Group.IsSolvable X],
      Nat.card X = m → m ∣ w.n → w.k*m ≤ w.n*classes X →
      NormalAt w.s X ∨ NormalAt w.r X from this _ G rfl hn hk
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro X i f sol hx hd ht
    have hs : w.s.Prime := (w.sReal h).1
    have hr : w.r.Prime := (w.rReal h).1
    have : Fact w.s.Prime := ⟨hs⟩
    have : Fact w.r.Prime := ⟨hr⟩
    by_contra! both
    have : Nontrivial X := by
      rcases subsingleton_or_nontrivial X with h0|h0
      · exact (both.1 ((normalAt_iff hs default).mpr
          ⟨fun x _ y => by rw [Subsingleton.elim (y*x*y⁻¹) 1]; exact one_mem _⟩)).elim
      exact h0
    obtain ⟨V,p,hp,hpv,hV,hA,hm⟩ := chief_layer (G := X)
    have : Fact p.Prime := ⟨hp⟩
    subst m
    have hq : w.k * Nat.card (X ⧸ V) ≤ w.n * classes (X ⧸ V) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := V))
      rw [← V.index_eq_card,mul_left_comm,V.card_mul_index]
      exact ht.trans ((Nat.mul_le_mul_left w.n (quotient_mono V)).trans_eq (by ring))
    have hi := ih _ (quotient_lt V hm.1) (X ⧸ V) rfl (V.index_dvd_card.trans hd) hq
    have hpd : p ∣ Nat.card V :=
      hpv.card_eq_or_dvd.resolve_left (V.one_lt_card_iff_ne_bot.mpr hm.1).ne'
    rcases w.support h hp (hpd.trans (V.card_subgroup_dvd_card.trans hd)) with rfl|rfl
    · exact moving_layer w h hd ht V hm hpv both.2 both.1
        (hi.resolve_left fun hh => both.1 (normal_lift hs V hpv hh))
    have hh := hi.resolve_right fun hh => both.2 (normal_lift hr V hpv hh)
    rw [er,es] at both
    rw [er] at hpv
    rw [es] at hh
    rw [en,ek] at ht
    exact moving_layer v h' (hd.trans en.dvd) ht V hm hpv both.1 both.2 hh

end Kourovka2052.Phase2
