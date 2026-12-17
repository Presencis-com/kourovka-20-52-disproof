module

public import Kourovka2052.HallAction

@[expose] public section

/-! Three two-prime orders when at least one Sylow subgroup is normal. -/

namespace Kourovka2052.Phase2
open Subgroup

variable {X : Type} [Group X] [Finite X] [Group.IsSolvable X]

lemma counts_of_order {n} (hn : Nat.card X = n) (ho : Odd n) :
    classes X ∈ cert_counts database n :=
  counts_sound group_laws ⟨X,inferInstance,inferInstance,inferInstance,ho,hn,rfl⟩

lemma count125 (hn : Nat.card X = 125) : classes X = 29 ∨ classes X = 125 := by
  have ht := counts_of_order hn (Nat.odd_iff.mpr (by decide))
  rw [show cert_counts database 125 = [29,125] by decide +kernel] at ht
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using ht

lemma count2187 (hn : Nat.card X = 2187) : classes X ≤ 891 ∨ classes X = 2187 := by
  have h : (cert_counts database 2187).all (fun u => decide (u ≤ 891 ∨ u = 2187)) =
      true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ (counts_of_order hn (Nat.odd_iff.mpr (by decide))))

lemma count729 (hn : Nat.card X = 729) : classes X ≤ 57 ∨ 63 ≤ classes X := by
  have h : (cert_counts database 729).all (fun u => decide (u ≤ 57 ∨ 63 ≤ u)) =
      true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ (counts_of_order hn (Nat.odd_iff.mpr (by decide))))

lemma count27 (hn : Nat.card X = 27) : classes X = 11 ∨ classes X = 27 := by
  have h : (cert_counts database 27).all (fun u => decide (u = 11 ∨ u = 27)) =
      true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ (counts_of_order hn (Nat.odd_iff.mpr (by decide))))

omit [Finite X] [Group.IsSolvable X] in
lemma class_sq {p} (hp : Nat.Prime p) (hn : Nat.card X = p^2) : classes X = p^2 := by
  have : Fact p.Prime := ⟨hp⟩
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq hn
  exact (classes_comm X).trans hn

omit [Finite X] [Group.IsSolvable X] in
lemma class_prime {p} (hp : Nat.Prime p) (hn : Nat.card X = p) : classes X = p := by
  have : Fact p.Prime := ⟨hp⟩
  have := (isCyclic_of_prime_card hn).isMulCommutative
  exact (classes_comm X).trans hn

variable (N S : Subgroup X) [N.Normal]

theorem normal121 (he : IsComplement' N S) (hn : Nat.card N = 121)
    (hs : Nat.card S = 2187) (hk : classes X = 2483) : False := by
  let K := actorKernel N S
  have hi : K.index ∣ 3 := by
    have h := actor_dvd N S (by decide : Nat.Prime 11) (d := 2) hn
    rw [hs] at h
    exact h
  have hw : classes N = 121 := class_sq (by decide : Nat.Prime 11) hn
  rcases (Nat.dvd_prime Nat.prime_three).mp hi with h|h
  · have hh := trivial_actor N S he h
    rw [hw] at hh
    omega
  obtain ⟨a,ha⟩ := outside K (by omega)
  obtain ⟨C,hc,hm,hf⟩ := actor_fixed N S Nat.prime_three (e := 7) hs (by rw [hn]; decide) a ha
  have hd := C.card_subgroup_dvd_card
  rw [hn] at hd hc hm
  change 121%3 = Nat.card C%3 at hm
  obtain ⟨i,hi',hh⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp
    (show Nat.card C ∣ 11^2 from hd)
  have h1 : Nat.card C = 1 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact hh
    · change Nat.card C = 11 at hh; omega
    · change Nat.card C = 121 at hh; omega
  have hf' : fixed N a.val = 1 := by
    rw [hf]
    have : 0 < classes C := Nat.card_pos
    have := classes_le C
    omega
  have eq := actor_prime N S he Nat.prime_three h a ha
  change 3 * classes X = classes N * classes K + (3^2 - 1) * (fixed N a.val * fixed K a) at eq
  rw [hw,hf'] at eq
  have ht := prime_formula K Nat.prime_three h ha
  have hlo := subgroup_mono K
  rw [h] at hlo
  have hv := count729 (X := K) (by rw [card_by_index,hs,h])
  omega

theorem normal125 (he : IsComplement' N S) (hn : Nat.card N = 125)
    (hr : Nat.card S = 27 ∧ classes X = 191 ∨ Nat.card S = 2187 ∧ classes X = 11231) :
    False := by
  let K := actorKernel N S
  have hi : K.index ∣ 3 := by
    have h := actor_dvd N S (by decide : Nat.Prime 5) (d := 3) hn
    rcases hr with ⟨hs,_⟩|⟨hs,_⟩ <;> rw [hs] at h <;> exact h
  have hw := count125 hn
  rcases (Nat.dvd_prime Nat.prime_three).mp hi with h|h
  · have hh := trivial_actor N S he h
    rcases hw with hw|hw <;> rw [hw] at hh <;> omega
  obtain ⟨a,ha⟩ := outside K (by omega)
  have hs : a.val^(3^7) = 1 := by
    have hh : a^(3^7) = 1 := orderOf_dvd_iff_pow_eq_one.mp
      ((_root_.orderOf_dvd_natCard a).trans (by rcases hr with ⟨hs,_⟩|⟨hs,_⟩ <;> rw [hs] <;> decide))
    exact congrArg Subtype.val hh
  let C := (centralizer ({a.val} : Set X)).subgroupOf N
  have hlt : Nat.card C < Nat.card N := by
    rw [← card_top (G := N)]
    refine card_lt_of_lt (lt_top_iff_ne_top.mpr fun heq => ha ?_)
    intro x hx
    exact mem_centralizer_singleton_iff.mp (show (⟨x,hx⟩ : N) ∈ C from heq.symm ▸ mem_top _)
  have hm : Nat.card N % 3 = Nat.card C % 3 := inner_mod N Nat.prime_three _ hs
  have hd := C.card_subgroup_dvd_card
  rw [hn] at hd hlt hm
  obtain ⟨i,hi',hh⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp
    (show Nat.card C ∣ 5^3 from hd)
  have hc : Nat.card C = 5 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · change Nat.card C = 1 at hh; omega
    · exact hh
    · change Nat.card C = 25 at hh; omega
    · change Nat.card C = 125 at hh; omega
  have hf : fixed N a.val = 5 :=
    (coprime_classes N Nat.prime_three _ hs (by rw [hn]; decide)).trans
      (class_prime (by decide) hc)
  have eq := actor_prime N S he Nat.prime_three h a ha
  change 3 * classes X = classes N * classes K + (3^2 - 1) * (fixed N a.val * fixed K a) at eq
  rw [hf] at eq
  have ht := prime_formula K Nat.prime_three h ha
  rcases hw with hw|hw <;> rw [hw] at eq
  · rcases hr with ⟨hS,hk⟩|⟨hS,hk⟩
    · have hv : classes K = 9 := class_sq Nat.prime_three (by rw [card_by_index,hS,h]; try decide)
      omega
    have hu := count2187 hS
    have hv := classes_le K
    rw [card_by_index,hS,h] at hv
    have hl := subgroup_mono K
    rw [h] at hl
    omega
  omega

omit [Group.IsSolvable X] in
lemma eleven_fixes (hn : Nat.card N = 2187) (hs : Nat.card S = 121)
    (a : S) (ha : a ∉ actorKernel N S) : fixed N a.val = 9 := by
  obtain ⟨C,hc,hm,hf⟩ := actor_fixed N S (by decide : Nat.Prime 11) (e := 2) hs
    (by rw [hn]; decide) a ha
  have hd := C.card_subgroup_dvd_card
  rw [hn] at hd hc hm
  change 2187%11 = Nat.card C%11 at hm
  obtain ⟨i,hi,hh⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (show Nat.card C ∣ 3^7 from hd)
  have h9 : Nat.card C = 9 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change Nat.card C = 1 at hh; omega
    · change Nat.card C = 3 at hh; omega
    · exact hh
    · change Nat.card C = 27 at hh; omega
    · change Nat.card C = 81 at hh; omega
    · change Nat.card C = 243 at hh; omega
    · change Nat.card C = 729 at hh; omega
    · change Nat.card C = 2187 at hh; omega
  exact hf.trans (class_sq Nat.prime_three h9)

theorem normal2187_11 (he : IsComplement' N S) (hn : Nat.card N = 2187)
    (hs : Nat.card S = 121) (hk : classes X = 2483) : False := by
  let K := actorKernel N S
  have hi := K.index_dvd_card
  rw [hs] at hi
  have hu := count2187 hn
  have hw : classes S = 121 := class_sq (by decide : Nat.Prime 11) hs
  obtain ⟨i,hi',hh⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp
    (show K.index ∣ 11^2 from hi)
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · have ht := trivial_actor N S he hh
    rw [hw] at ht
    omega
  · obtain ⟨a,ha⟩ := outside K (by rw [hh]; decide)
    have hf := eleven_fixes N S hn hs a ha
    have hv : classes K = 11 := class_prime (by decide) (by rw [card_by_index,hs,hh]; try decide)
    have ht := prime_formula K (by decide : Nat.Prime 11) hh ha
    have eq := actor_prime N S he (by decide : Nat.Prime 11) hh a ha
    change 11 * classes X = classes N * classes K + (11^2 - 1) * (fixed N a.val * fixed K a) at eq
    rw [hf,hv] at eq
    omega
  have hb : K = ⊥ := by
    exact eq_of_le_of_card_ge bot_le (by rw [card_bot,card_by_index K,hs,hh]; try decide) |>.symm
  have h := full_actor_bound N S he (z := 9) (fun a ha =>
    (eleven_fixes N S hn hs a (by change a ∉ K; rw [hb,mem_bot]; exact ha)).le)
  rw [hs,hk] at h
  omega

theorem normal2187_5 (he : IsComplement' N S) (hn : Nat.card N = 2187)
    (hs : Nat.card S = 125) (hk : classes X = 11231) : False := by
  let K := actorKernel N S
  have hi : K.index ∣ 5 := by
    have h := actor_dvd N S Nat.prime_three (d := 7) hn
    rw [hs] at h
    exact h
  have hu := count2187 hn
  have hp : Nat.Prime 5 := by decide
  rcases (Nat.dvd_prime hp).mp hi with h|h
  · have ht := trivial_actor N S he h
    rcases count125 hs with hw|hw <;> rw [hw] at ht <;> omega
  obtain ⟨a,ha⟩ := outside K (by omega)
  obtain ⟨C,hc,hm,hf⟩ := actor_fixed N S hp (e := 3) hs (by rw [hn]; decide) a ha
  have hd := C.card_subgroup_dvd_card
  rw [hn] at hd hc hm
  change 2187%5 = Nat.card C%5 at hm
  obtain ⟨i,hi',hh⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (show Nat.card C ∣ 3^7 from hd)
  have h27 : Nat.card C = 27 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change Nat.card C = 1 at hh; omega
    · change Nat.card C = 3 at hh; omega
    · change Nat.card C = 9 at hh; omega
    · exact hh
    · change Nat.card C = 81 at hh; omega
    · change Nat.card C = 243 at hh; omega
    · change Nat.card C = 729 at hh; omega
    · change Nat.card C = 2187 at hh; omega
  have hv : classes K = 25 := class_sq hp (by rw [card_by_index,hs,h]; try decide)
  have eq := actor_prime N S he hp h a ha
  change 5 * classes X = classes N * classes K + (5^2 - 1) * (fixed N a.val * fixed K a) at eq
  have hl := fixed_le K a
  rw [hv,hf] at eq
  rcases count27 h27 with hw|hw <;> rw [hw] at eq <;> omega

end Kourovka2052.Phase2
