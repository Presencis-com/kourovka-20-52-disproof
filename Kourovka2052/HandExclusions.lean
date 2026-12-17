module

public import Kourovka2052.MovingLayer

@[expose] public section

/-! Discharge all twelve remaining orders. Each projection uses a record
of the actual complement from the same group. -/

namespace Kourovka2052.Phase2
open Subgroup

lemma normal_complement {G : Type} [Group G] [Finite G] {p a : ℕ}
    (hp : Nat.Prime p) (ha : 0 < a) (hd : p^a ∣ Nat.card G)
    (hd' : ¬p^(a+1) ∣ Nat.card G) (hn : NormalAt p G) :
    ∃ N S : Subgroup G, N.Normal ∧ IsComplement' N S ∧
      Nat.card N = p^a ∧ Nat.card S = Nat.card G / p^a := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have := (normalAt_iff hp P).mp hn
  have he : Nat.card P = p^a := sylowSize (factor_at hp ha hd hd') P
  obtain ⟨S,hS,hs⟩ := hall_complement p P
  exact ⟨P.1,S,inferInstance,hS,he,by rw [hs,index_eq_card_div,he]⟩

theorem exclude264627 (h : realized 264627 2483) : False := by
  obtain ⟨G,i,f,s,_,hn,hk⟩ := h
  have hh : NormalAt 3 G ∨ NormalAt 11 G :=
    one_normal _ _ Direction.good11 Direction.good11rev rfl rfl rfl rfl hn.dvd
      (by dsimp only; omega)
  rcases hh with h|h
  · obtain ⟨N,S,hN,he,hv,hs⟩ := normal_complement Nat.prime_three (a := 7) (by decide)
      (by rw [hn]; decide) (by rw [hn]; decide) h
    exact normal2187_11 N S he hv (by rw [hs,hn]; try decide) hk
  obtain ⟨N,S,hN,he,hv,hs⟩ := normal_complement (by decide : Nat.Prime 11) (a := 2)
    (by decide) (by rw [hn]; decide) (by rw [hn]; decide) h
  exact normal121 N S he hv (by rw [hs,hn]; try decide) hk

theorem exclude273375 (h : realized 273375 11231) : False := by
  obtain ⟨G,i,f,s,_,hn,hk⟩ := h
  have hh : NormalAt 3 G ∨ NormalAt 5 G :=
    one_normal _ _ Direction.good5 Direction.good5rev rfl rfl rfl rfl hn.dvd
      (by dsimp only; omega)
  rcases hh with h|h
  · obtain ⟨N,S,hN,he,hv,hs⟩ := normal_complement Nat.prime_three (a := 7) (by decide)
      (by rw [hn]; decide) (by rw [hn]; decide) h
    exact normal2187_5 N S he hv (by rw [hs,hn]; try decide) hk
  obtain ⟨N,S,hN,he,hv,hs⟩ := normal_complement (by decide : Nat.Prime 5) (a := 3)
    (by decide) (by rw [hn]; decide) (by rw [hn]; decide) h
  exact normal125 N S he hv (.inr ⟨by rw [hs,hn]; try decide,hk⟩)

theorem exclude266625 (e : Evidence 3375 (.cyclic 3 191 165)) : False := by
  obtain ⟨G,i,f,s,_,hn,hk⟩ := cyclic_parent e
  have hp : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp⟩
  have hh : NormalAt 5 G := (normalAt_iff hp (default : Sylow 5 G)).mpr
    (no_out_normal _ G rfl 5 hp (by
      rw [hn,hk]
      exact quiet_sound (fs := [⟨3,3⟩,⟨5,3⟩]) (by decide) (by decide)) _)
  obtain ⟨N,S,hN,he,hv,hs⟩ := normal_complement hp (a := 3) (by decide)
    (by rw [hn]; decide) (by rw [hn]; decide) hh
  exact normal125 N S he hv (.inl ⟨by rw [hs,hn]; try decide,hk⟩)

lemma single {n k p z} (h : projects actualTrace n k [(p,[z])])
    (hp : Nat.Prime p) (hd : p ∣ n) (hd' : ¬p^2 ∣ n) : Evidence (n/p) z := by
  obtain ⟨y,hy,he⟩ := h (p,[z]) List.mem_cons_self
  have hy' : y = z := List.mem_singleton.mp hy
  subst y
  simpa only [pow_one] using untrace (a := 1) he hp (by decide) (by rwa [pow_one]) hd'

set_option maxHeartbeats 1200000 in
theorem hand_exclusions {n : ℕ} (h : realized n (n-262144))
    (hs : survives targets actualTrace n) : False := by
  obtain ⟨gs,hg,ht⟩ := hs
  unfold targets at hg
  split_ifs at hg <;> first | contradiction | (subst n; injection hg with he; subst gs)
  · exact exclude262521 (single ht (by decide +kernel) (by decide) (by decide))
  · obtain ⟨z,hz,he⟩ := ht (records263169.head (by decide)) (by decide)
    exact exclude263169 z hz (untrace (a := 2) he (by decide) (by decide) (by decide) (by decide))
  · obtain ⟨z,hz,he⟩ := ht (31,[.cyclic 3 201 131,.cyclic 15 377 567]) (by decide)
    have hh : Evidence 8505 z :=
      untrace (a := 1) he (by decide) (by decide) (by decide) (by decide)
    change z ∈ [Record.cyclic 3 201 131,.cyclic 15 377 567] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> exact exclude263655 hh (by decide)
  · exact exclude264627 h
  · exact exclude265275 (single ht (by decide) (by decide) (by decide))
  · obtain ⟨z,hz,he⟩ := ht (73,[.cyclic 3 125 159,.cyclic 9 701 405]) (by decide)
    have hh : Evidence 3645 z :=
      untrace (a := 1) he (by decide) (by decide) (by decide) (by decide)
    change z ∈ [Record.cyclic 3 125 159,.cyclic 9 701 405] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> exact exclude266085 hh (by decide)
  · exact exclude266625 (single ht (by decide) (by decide) (by decide))
  · obtain ⟨G,i,f,_,_,hn,hk⟩ := h
    exact exclude268119 hn hk
  · have he : projects actualTrace 269325 (269325-262144) [(19,[.cyclic 3 431 1125])] :=
      fun g hg => ht g (List.mem_cons_of_mem _ hg)
    exact exclude269325 (single he (by decide) (by decide) (by decide))
  · exact exclude270945 (single ht (by decide +kernel) (by decide) (by decide))
  · exact exclude273375 h
  exact exclude299475 h

end Kourovka2052.Phase2
