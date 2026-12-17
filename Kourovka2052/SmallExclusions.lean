module

public import Kourovka2052.PlaneLines
public import Kourovka2052.SieveData

@[expose] public section

/-! Central Hall factors and cyclic records at the smaller orders. -/

namespace Kourovka2052.Phase2
open Subgroup

lemma untrace {n k p a z} (t : actualTrace n k p z) (hp : p.Prime)
    (_ha : 0 < a) (hd : p^a ∣ n) (hd' : ¬p^(a+1) ∣ n) :
    Evidence (n / p^a) z := by
  obtain ⟨⟨q,b⟩,hx,rfl,_,he⟩ := t
  have hn : n ≠ 0 := fun eq => hd' (by rw [eq]; exact dvd_zero _)
  have h₁ := (hp.pow_dvd_iff_le_factorization hn).mp hd
  have h₂ := mt (hp.pow_dvd_iff_le_factorization hn).mpr hd'
  have hb : b = n.factorization q := hx.2.2
  dsimp only at h₁ h₂
  rw [show a = b by omega]
  exact he

lemma cyclic_data {h m u v} (e : Evidence h (.cyclic m u v)) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (_ : Group.IsSolvable H) (N : Subgroup H),
      Odd (Nat.card H) ∧ Nat.card H = h ∧ AbelianKernel N ∧ N.index = m ∧
      classes H = u ∧ classes N = v := by
  cases e with
  | cyclic H N ho hh hn => exact ⟨H,inferInstance,inferInstance,inferInstance,N,ho,hh,hn,rfl,rfl,rfl⟩

lemma cyclic_parent {h m u v} (e : Evidence h (.cyclic m u v)) : realized h u := by
  obtain ⟨H,i,f,s,N,o,rfl,_,_,rfl,_⟩ := cyclic_data e
  exact ⟨H,i,f,s,o,rfl,rfl⟩

lemma lower_out {n k k' p} (h : NoOut n k p) (le : k ≤ k') : NoOut n k' p := by
  rintro s ⟨hr,hd,hp,d,hd',ht,he,hb⟩
  exact h s ⟨hr,hd,hp,d,hd',ht,he,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)).trans hb⟩

lemma lower_in {n k k' p} (h : NoIn n k p) (le : k ≤ k') : NoIn n k' p := by
  rintro r ⟨hr,hd,hp,d,hd',ht,he,hb⟩
  exact h r ⟨hr,hd,hp,d,hd',ht,he,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)).trans hb⟩

lemma small_dvd {n k fs x} (r : realized n k) (hf : factored n fs = true)
    (hx : x ∈ fs) (ha : Factor.a x ≤ 2) (hq : quiet n k x.p fs = true)
    (ht : untouched n k x fs = true) : x.q ∣ k := by
  obtain ⟨a,b,_,_,he,hi⟩ := group_laws.direct r (factor_real hf hx)
    (quiet_sound hf hq) (untouched_sound hf hx ht)
  exact ⟨b,by rw [← hi ha,he]⟩

variable {G : Type} [Group G] [Finite G]

lemma central_dvd {p} (hp : p.Prime) (P : Sylow p G) [P.1.Normal]
    (h : P.1 ≤ center G) : Nat.card P ∣ classes G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨H,hh,_⟩ := hall_complement p P
  have : H.Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_le_iff.mp
    rw [← hh.sup_eq_top]
    exact sup_le (h.trans (center_le_centralizer _ |>.trans (centralizer_le_normalizer _)))
      H.le_normalizer
  have : IsMulCommutative P := isMulCommutative_iff.mpr fun x y =>
    Subtype.ext (mem_center_iff.mp (h y.2) x.val)
  exact ⟨classes H,by rw [isolated_classes _ _ hh,classes_comm P]⟩

lemma card_by_index (N : Subgroup G) : Nat.card N = Nat.card G / N.index :=
  (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero N.index_ne_zero_of_finite)
    N.card_mul_index.symm).symm

theorem exclude262521 (e : Evidence 567 (.cyclic 21 135 11)) : False := by
  obtain ⟨H,i,f,s,N,_,hn,hN,hi,hk,_⟩ := cyclic_data e
  have hf : factored 567 [⟨3,4⟩,⟨7,1⟩] = true := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 7 H := default
  have hp : Nat.card P = 7 := sylowSize (factor_at (p := 7) (a := 1) (by decide)
    (by decide) (by rw [hn]; decide) (by rw [hn]; decide)) P
  have hP : P.1.Normal := no_out_normal _ H rfl 7 (by decide)
    (by rw [hn,hk]; exact quiet_sound hf (by decide)) P
  have hd : Disjoint P.1 N := disjoint_of_coprime_natCard
    (by rw [hp,card_by_index N,hi,hn]; decide)
  have hc : P.1 ≤ center H := by
    apply commutator_top_left_eq_bot_iff_le_center.mp
    apply le_bot_iff.mp
    exact (le_inf (commutator_top_left_le_iff.mpr hP)
      ((commutator_mono le_top le_top).trans hN.2)).trans (disjoint_iff.mp hd).le
  have hd' := central_dvd (by decide : Nat.Prime 7) P hc
  rw [hp,hk] at hd'
  exact (by decide : ¬7 ∣ 135) hd'

theorem exclude265275 (e : Evidence 2025 (.cyclic 5 505 101)) : False := by
  have hf : factored 2025 [⟨3,4⟩,⟨5,2⟩] = true := by decide
  have h : 25 ∣ 505 := small_dvd (x := ⟨5,2⟩) (cyclic_parent e) hf
    (by simp) (by decide) (by decide) (by decide)
  exact (by decide : ¬25 ∣ 505) h

theorem exclude270945 (e : Evidence 1215 (.cyclic 3 143 117)) : False := by
  have hf : factored 1215 [⟨3,5⟩,⟨5,1⟩] = true := by decide
  have h : 5 ∣ 143 := small_dvd (x := ⟨5,1⟩) (cyclic_parent e) hf
    (by simp) (by decide) (by decide) (by decide)
  exact (by decide : ¬5 ∣ 143) h

lemma five_normal_dvd (P : Sylow 5 G) [P.1.Normal]
    (hn : Nat.card G = 405 ∨ Nat.card G = 1215 ∨ Nat.card G = 3645) : 5 ∣ classes G := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp : Nat.card P = 5 := sylowSize (factor_at (p := 5) (a := 1) (by decide)
    (by decide) (by rcases hn with h|h|h <;> rw [h] <;> decide)
    (by rcases hn with h|h|h <;> rw [h] <;> decide)) P
  have hin : NoIn (Nat.card G) (classes G) 5 := by
    apply lower_in (k := 0) _ (Nat.zero_le _)
    rcases hn with h|h|h <;> rw [h]
    · exact untouched_sound (x := ⟨5,1⟩) (fs := [⟨3,4⟩,⟨5,1⟩]) (by decide) (by simp) (by decide)
    · exact untouched_sound (x := ⟨5,1⟩) (fs := [⟨3,5⟩,⟨5,1⟩]) (by decide) (by simp) (by decide)
    exact untouched_sound (x := ⟨5,1⟩) (fs := [⟨3,6⟩,⟨5,1⟩]) (by decide) (by simp) (by decide)
  obtain ⟨H,h,he⟩ := hall_complement 5 P
  have hc := no_in_centralizes _ G rfl 5 (by decide) hin P.1 H inferInstance P.isPGroup
    (by rw [he]; exact P.not_dvd_index)
  have : H.Normal := normalizer_eq_top_iff.mp (top_le_iff.mp (by
    rw [← h.sup_eq_top]
    exact sup_le ((le_centralizer_iff.mp hc).trans (centralizer_le_normalizer _)) H.le_normalizer))
  have : IsMulCommutative P := (isCyclic_of_prime_card (p := 5) hp).isMulCommutative
  rw [isolated_classes _ _ h,classes_comm P,hp]
  exact dvd_mul_right _ _

lemma five_pair [Group.IsSolvable G] (N : Subgroup G) [N.Normal]
    (hg : Nat.card G = 1215 ∨ Nat.card G = 3645)
    (hn : Nat.card N = 405 ∧ 21 < classes N ∨ Nat.card N = 1215 ∧ 63 < classes N) :
    5 ∣ classes G ∧ 5 ∣ classes N := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let R : Sylow 5 N := default
  have hn' : Nat.card N = 405 ∨ Nat.card N = 1215 := hn.imp And.left And.left
  have hout : NoOut (Nat.card N) (classes N) 5 := by
    rcases hn with ⟨h,hk⟩|⟨h,hk⟩ <;> rw [h]
    · exact lower_out (k := 22) (quiet_sound (fs := [⟨3,4⟩,⟨5,1⟩]) (by decide) (by decide)) hk
    exact lower_out (k := 64) (quiet_sound (fs := [⟨3,5⟩,⟨5,1⟩]) (by decide) (by decide)) hk
  have hr : R.1.Normal := no_out_normal _ N rfl 5 (by decide) hout R
  have : R.1.Characteristic := R.characteristic_of_normal hr
  have hs : Nat.card R = 5 := sylowSize (factor_at (p := 5) (a := 1) (by decide)
    (by decide) (by rcases hn' with h|h <;> rw [h] <;> decide)
    (by rcases hn' with h|h <;> rw [h] <;> decide)) R
  have hx := factor_at (G := G) (p := 5) (a := 1) (by decide) (by decide)
    (by rcases hg with h|h <;> rw [h] <;> decide)
    (by rcases hg with h|h <;> rw [h] <;> decide)
  let P : Sylow 5 G := Sylow.ofCard (R.1.map N.subtype)
    (by rw [card_subtype,hs,← hx.2.2]; rfl)
  have : P.1.Normal := show (R.1.map N.subtype).Normal from inferInstance
  exact ⟨five_normal_dvd P (.inr hg),five_normal_dvd R (hn'.imp_right Or.inl)⟩

theorem exclude266085 {m u v} (e : Evidence 3645 (.cyclic m u v))
    (hr : m = 3 ∧ u = 125 ∧ v = 159 ∨ m = 9 ∧ u = 701 ∧ v = 405) : False := by
  obtain ⟨H,i,f,s,N,_,hn,hN,hi,hk,hv⟩ := cyclic_data e
  have := hN.1
  have h := card_by_index N
  rw [hn,hi] at h
  obtain ⟨a,b⟩ := five_pair N (.inr hn) (by
    rcases hr with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩ <;> norm_num at h <;> omega)
  omega

lemma seven_record {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (hn : Nat.card G = 8505) (hk : classes G = 201 ∨ classes G = 377) : False := by
  have hf : factored 8505 [⟨3,5⟩,⟨5,1⟩,⟨7,1⟩] = true := by decide
  have hx : Factor.Real ⟨7,1⟩ 8505 := factor_real hf (by simp)
  have h : realized 8505 (classes G) :=
    ⟨G,inferInstance,inferInstance,inferInstance,Nat.odd_iff.mpr (by decide),hn,rfl⟩
  have hq : NoOut 8505 (classes G) 7 := lower_out (k := 0) (quiet_sound hf (by decide)) (by omega)
  obtain ⟨z,hz,he,ht⟩ := group_laws.action h hx hq (by decide)
  change Extension realized 7 7 1215 z at hz
  cases hz with
  | split hs => exact (by decide : 7 ≠ 7^2) hs
  | @cyclic m u v hm hu hv hi =>
    have hd : m ∣ 3 := Nat.dvd_gcd hm.1 hm.2
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with rfl|rfl
    · have h' : u = v := of_decide_eq_true hi
      change classes G = u + 6*v at he
      omega
    change classes G = u + 2*v at he
    obtain ⟨J,i,f,s,N,_,hj,hN,hi,hj',hn'⟩ := cyclic_data
      (untrace (a := 1) ht (by decide) (by decide) (by decide) (by decide))
    have := hN.1
    have hh := subgroup_mono N
    rw [hi] at hh
    obtain ⟨a,b⟩ := five_pair N (.inl hj) (.inl ⟨by rw [card_by_index,hj,hi]; decide,by omega⟩)
    omega

theorem exclude263655 {m u v} (e : Evidence 8505 (.cyclic m u v))
    (hr : u = 201 ∨ u = 377) : False := by
  obtain ⟨G,i,f,s,_,hn,rfl⟩ := cyclic_parent e
  exact seven_record hn hr

end Kourovka2052.Phase2
