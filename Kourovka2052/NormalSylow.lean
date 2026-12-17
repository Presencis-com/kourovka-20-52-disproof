module

public import Kourovka2052.ArrowBound

@[expose] public section

/-! Quotient induction for normality and isolation. The center of a normal
prime-power subgroup supplies an abelian layer at each induction step. -/

namespace Kourovka2052.Phase2
open Subgroup

universe u
variable {G : Type u} [Group G] [Finite G] {p r : ℕ}

lemma arrow_up (N : Subgroup G) [N.Normal]
    (h : Arrow (Nat.card (G ⧸ N)) (classes (G ⧸ N)) r p) :
    Arrow (Nat.card G) (classes G) r p := by
  obtain ⟨hr,hd,hp,d,hd',ht,he,hb⟩ := h
  refine ⟨hr,hd.trans N.index_dvd_card,hp,d,hd',ht.trans N.index_dvd_card,he,?_⟩
  calc
    _ ≤ (Nat.card N * classes (G ⧸ N))*r^2*p^d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (quotient_mono N))
    _ = Nat.card N * (classes (G ⧸ N)*r^2*p^d) := by ring
    _ ≤ Nat.card N * (N.index * (p^d+r^2-1)) := Nat.mul_le_mul_left _ hb
    _ = _ := by rw [← mul_assoc,N.card_mul_index]

lemma abelian_layer (P : Subgroup G) [P.Normal] (hp : p.Prime)
    (hP : IsPGroup p P) (hne : P ≠ ⊥) :
    ∃ N : Subgroup G, N.Normal ∧ IsMulCommutative N ∧ N ≠ ⊥ ∧ N ≤ P := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial P := P.nontrivial_iff_ne_bot.mpr hne
  have := hP.center_nontrivial
  refine ⟨P ⊓ centralizer (P : Set G),inferInstance,?_,?_,inf_le_left⟩
  · exact isMulCommutative_iff.mpr fun x y =>
      Subtype.ext (y.property.2 x.val x.property.1)
  obtain ⟨z,hz⟩ := exists_ne (1 : center P)
  intro he
  have hm : z.val.val ∈ P ⊓ centralizer (P : Set G) :=
    ⟨z.val.property,fun x hx => congrArg Subtype.val (mem_center_iff.mp z.property ⟨x,hx⟩)⟩
  rw [he] at hm
  exact hz (Subtype.ext (Subtype.ext (mem_bot.mp hm)))

lemma le_of_no_actor (H N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hp : p.Prime) (hN : IsPGroup p N) (hne : ¬p ∣ Nat.card H)
    (h : ∀ r, Nat.Prime r → r ∣ Nat.card H → ¬Arrow (Nat.card G) (classes G) r p) :
    H ≤ centralizer (N : Set G) := by
  let C := centralizer (N : Set G)
  by_contra hb
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (show C.relIndex H ≠ 1 from
    fun he => hb (relIndex_eq_one.mp he))
  have hd' := hd.trans (relIndex_dvd_card C H)
  exact h r hr hd' (arrow_of_action hp hr (fun he => hne (he.symm ▸ hd'))
    N hN (hd.trans (relIndex_dvd_index_of_normal C H)))

theorem no_out_normal (n : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = n → ∀ p : ℕ, Nat.Prime p → NoOut n (classes G) p →
      ∀ P : Sylow p G, P.1.Normal := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G instG finG solvG hn p hp h P
    have : Fact p.Prime := ⟨hp⟩
    subst n
    rcases subsingleton_or_nontrivial G with hG|hG
    · exact ⟨fun x _ y => by rw [Subsingleton.elim (y*x*y⁻¹) 1]; exact one_mem _⟩
    obtain ⟨Q,hQ,hne,r,hr,hR⟩ := solubleNormal (G := G)
    obtain ⟨N,hN,hab,hne',hle⟩ := abelian_layer Q hr hR hne
    have hn' := hR.to_le hle
    have hf := QuotientGroup.mk'_surjective N
    have him := ih _ (quotient_lt N hne') (G ⧸ N) rfl p hp
      (fun s hs => h s (arrow_up N hs)) (P.mapSurjective hf)
    have hcount : Nat.card (Sylow p (G ⧸ N)) = 1 :=
      (P.mapSurjective hf).card_eq_index_normalizer.trans
        (index_eq_one.mpr (normalizer_eq_top_iff.mpr him))
    have he := lift_sylow hf P hcount
    rw [QuotientGroup.ker_mk'] at he
    suffices hle' : N ≤ normalizer (P : Set G) by
      rw [sup_eq_left.mpr hle'] at he
      exact normalizer_eq_top_iff.mp he
    by_cases e : r = p
    · subst r
      exact (hn'.le_sylow_of_normal P).trans P.1.le_normalizer
    obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp P.isPGroup
    have hne'' : ¬r ∣ Nat.card P := by
      rw [hk]
      exact fun hd => e (Nat.prime_eq_prime_of_dvd_pow hr hp hd)
    have hc : P.1 ≤ centralizer (N : Set G) := by
      refine le_of_no_actor P.1 N hr hn' hne'' ?_
      intro s hs hd
      rw [hk] at hd
      rw [Nat.prime_eq_prime_of_dvd_pow hs hp hd]
      exact h r
    exact (le_centralizer_iff.mp hc).trans (centralizer_le_normalizer _)

omit [Finite G] in
lemma centralize_lift (P H N : Subgroup G) [N.Normal] (hc : Nat.Coprime (Nat.card N) (Nat.card H))
    (hN : H ≤ centralizer (N : Set G))
    (hQ : H.map (QuotientGroup.mk' N) ≤ centralizer (P.map (QuotientGroup.mk' N) : Set (G ⧸ N))) :
    H ≤ centralizer (P : Set G) := by
  intro a ha x hx
  let π := QuotientGroup.mk' N
  let c := x⁻¹*a*x*a⁻¹
  have hm : c ∈ N := by
    have he : π x * π a = π a * π x := hQ (mem_map_of_mem π ha) _ (mem_map_of_mem π hx)
    rw [← QuotientGroup.ker_mk' N]
    change π (x⁻¹*a*x*a⁻¹) = 1
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_assoc _ (π a),← he]
    group
  have he : x⁻¹*a*x = c*a := by unfold c; group
  have hpow : a ^ Nat.card H = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨a,ha⟩ : H)))
  have hcpow : c ^ Nat.card H = 1 := by
    have ht := congrArg (· ^ Nat.card H) he
    have eq : x⁻¹*a*x = x⁻¹*a*(x⁻¹)⁻¹ := by rw [inv_inv]
    rw [eq,conj_pow,(show Commute c a from hN ha c hm).mul_pow,hpow,mul_one,mul_one,
      mul_inv_cancel] at ht
    exact ht.symm
  have hp : c ^ Nat.card N = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨c,hm⟩ : N)))
  have h1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
    (orderOf_dvd_of_pow_eq_one hp) (orderOf_dvd_of_pow_eq_one hcpow))
  rw [h1,one_mul] at he
  exact (inv_mul_eq_iff_eq_mul.mp (by rw [← mul_assoc]; exact he : x⁻¹*(a*x) = a)).symm

theorem no_in_centralizes (n : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n →
      ∀ p : ℕ, Nat.Prime p → NoIn n (classes G) p →
      ∀ P H : Subgroup G, P.Normal → IsPGroup p P → ¬p ∣ Nat.card H →
        H ≤ centralizer (P : Set G) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G instG finG hn p hp h P H norm hp' hd
    subst n
    have : Fact p.Prime := ⟨hp⟩
    by_cases hb : P = ⊥
    · subst P
      intro a _ x hx
      rw [mem_bot.mp hx,one_mul,mul_one]
    obtain ⟨N,hN,hab,hne,hle⟩ := abelian_layer P hp hp' hb
    have hpN := hp'.to_le hle
    obtain ⟨d,hpow⟩ := IsPGroup.iff_card.mp hpN
    have hc : Nat.Coprime (Nat.card N) (Nat.card H) := by
      rw [hpow]
      exact (hp.coprime_iff_not_dvd.mpr hd).pow_left d
    refine centralize_lift P H N hc
      (le_of_no_actor H N hp hpN hd (fun r _ _ => h r)) ?_
    exact ih _ (quotient_lt N hne) (G ⧸ N) rfl p hp
      (fun r hr => h r (arrow_up N hr)) _ _
      (norm.map _ (QuotientGroup.mk'_surjective N)) (hp'.map _)
      (fun ht => hd (ht.trans (card_map_dvd _ _)))

theorem isolated_split [Group.IsSolvable G] (hp : p.Prime) (P : Sylow p G)
    (hout : NoOut (Nat.card G) (classes G) p) (hin : NoIn (Nat.card G) (classes G) p) :
    ∃ H : Subgroup G, IsComplement' P.1 H ∧ H.Normal ∧ classes G = classes P * classes H := by
  have : Fact p.Prime := ⟨hp⟩
  have : P.1.Normal := no_out_normal _ G rfl p hp hout P
  obtain ⟨H,h,he⟩ := hall_complement p P
  have hc := no_in_centralizes _ G rfl p hp hin P.1 H inferInstance P.isPGroup
    (by rw [he]; exact P.not_dvd_index)
  have hm : H.Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_le_iff.mp
    rw [← h.sup_eq_top]
    exact sup_le ((le_centralizer_iff.mp hc).trans (centralizer_le_normalizer _)) H.le_normalizer
  exact ⟨H,h,hm,isolated_classes _ _ h⟩

end Kourovka2052.Phase2
