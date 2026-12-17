module

public import Kourovka2052.AffineBound

@[expose] public section

/-! Descent through minimal normal abelian factors. -/

namespace Kourovka2052.Phase2
open Subgroup

variable {G : Type} [Group G] [Finite G] {s r : ℕ}

def MinimalLayer (V : Subgroup G) := V ≠ ⊥ ∧
  ∀ U : Subgroup G, U.Normal → U ≤ V → U = ⊥ ∨ U = V

lemma chief_layer [Group.IsSolvable G] [Nontrivial G] :
    ∃ (V : Subgroup G) (s : ℕ), Nat.Prime s ∧ IsPGroup s V ∧ V.Normal ∧
      IsMulCommutative V ∧ MinimalLayer V := by
  classical
  obtain ⟨P,hP,hn,s,hs,hsp⟩ := solubleNormal (G := G)
  obtain ⟨N,hN,hab,hne,hle⟩ := abelian_layer P hs hsp hn
  have : Finite (Subgroup G) := Finite.of_injective
    (fun U : Subgroup G => (U : Set G)) SetLike.coe_injective
  let := Fintype.ofFinite (Subgroup G)
  let T := Finset.univ.filter (fun U : Subgroup G => U.Normal ∧ U ≤ N ∧ U ≠ ⊥)
  have hm : N ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hN,le_rfl,hne⟩
  obtain ⟨V,hV,hmin⟩ := Finset.exists_min_image T (fun U => Nat.card U) ⟨_,hm⟩
  obtain ⟨_,hv,hl,hb⟩ := Finset.mem_filter.mp hV
  refine ⟨V,s,hs,hsp.to_le (hl.trans hle),hv,?_,hb,?_⟩
  · exact isMulCommutative_iff.mpr fun x y => Subtype.ext
      (congrArg (Subtype.val : N → G) (hab.is_comm.comm (inclusion hl x) (inclusion hl y)))
  intro U hu hu'
  exact or_iff_not_imp_left.mpr fun h => eq_of_le_of_card_ge hu'
    (hmin U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hu'.trans hl,h⟩))

def ChiefInduction (F : ∀ (G : Type) [Group G], Prop) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G], F G

theorem chief_induction (F : ∀ (G : Type) [Group G], Prop)
    (base : ∀ (G : Type) [Group G] [Subsingleton G], F G)
    (step : ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
      (V : Subgroup G) [V.Normal] [IsMulCommutative V] (s : ℕ), Nat.Prime s →
      IsPGroup s V → MinimalLayer V → F (G ⧸ V) → F G) : ChiefInduction F := by
  suffices ∀ n, ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = n → F G from fun G _ _ _ => this _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G i f sol hn
    rcases subsingleton_or_nontrivial G with h|h
    · exact base G
    obtain ⟨V,s,hs,hp,hv,ha,hm⟩ := chief_layer (G := G)
    exact step G V s hs hp hm (ih _ ((quotient_lt V hm.1).trans_eq hn) (G ⧸ V) rfl)

def NormalAt (p : ℕ) (G : Type) [Group G] := Nat.card (Sylow p G) = 1

lemma normalAt_iff {p} (hp : Nat.Prime p) (P : Sylow p G) :
    NormalAt p G ↔ P.1.Normal := by
  have : Fact p.Prime := ⟨hp⟩
  rw [NormalAt,P.card_eq_index_normalizer,index_eq_one]
  change normalizer (P.1 : Set G) = ⊤ ↔ P.1.Normal
  exact normalizer_eq_top_iff

lemma normal_lift {p} (hp : Nat.Prime p) (V : Subgroup G) [V.Normal]
    (hv : IsPGroup p V) (h : NormalAt p (G ⧸ V)) : NormalAt p G := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have he := lift_sylow (QuotientGroup.mk'_surjective V) P h
  rw [QuotientGroup.ker_mk' V] at he
  change normalizer (P.1 : Set G) ⊔ V = ⊤ at he
  rw [sup_eq_left.mpr ((hv.le_sylow_of_normal P).trans P.1.le_normalizer)] at he
  exact (normalAt_iff hp P).mpr (normalizer_eq_top_iff.mp he)

lemma normal_from_hall {p} (hp : Nat.Prime p) (M : Subgroup G) [M.Normal]
    (hi : ¬p ∣ M.index) (h : NormalAt p M) : NormalAt p G := by
  have : Fact p.Prime := ⟨hp⟩
  let R : Sylow p M := default
  have : R.1.Characteristic := R.characteristic_of_normal ((normalAt_iff hp R).mp h)
  have hd : ¬p ∣ (R.1.map M.subtype).index := by
    rw [index_map_subtype]
    exact fun h => (hp.dvd_mul.mp h).elim R.not_dvd_index hi
  exact (normalAt_iff hp ((R.isPGroup.map M.subtype).toSylow hd)).mpr
    (show (R.1.map M.subtype).Normal from inferInstance)

lemma mod_fixed_group (V P : Subgroup G) [V.Normal] (hp : Nat.Prime r)
    (hP : IsPGroup r P) :
    Nat.card V ≡ Nat.card (V ⊓ centralizer (P : Set G) : Subgroup G) [MOD r] := by
  have : Fact r.Prime := ⟨hp⟩
  let : MulAction P V := MulAction.compHom V ((MulAut.conjNormal (H := V)).comp P.subtype)
  have he : Nat.card (MulAction.fixedPoints P V) =
      Nat.card ((centralizer (P : Set G)).subgroupOf V) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    change (∀ a : P, MulAut.conjNormal a.val x = x) ↔ ∀ a ∈ P, a*x.val = x.val*a
    exact ⟨fun h a ha => mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (h ⟨a,ha⟩)),
      fun h a => Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (h a.val a.2))⟩
  rw [← card_subtype V,subgroupOf_map_subtype,inf_comm] at he
  rw [← he]
  exact hP.card_modEq_card_fixedPoints V

lemma lifted_normal (M P : Subgroup G) [M.Normal]
    (hp : Nat.Prime r) (Q : Sylow r G) (he : Q.1 = P)
    (h : NormalAt r (G ⧸ M)) : (P ⊔ M).Normal := by
  have : Fact r.Prime := ⟨hp⟩
  subst P
  have hn := (normalAt_iff hp (Q.mapSurjective (QuotientGroup.mk'_surjective M))).mp h
  have hh := hn.comap (QuotientGroup.mk' M)
  rw [Sylow.coe_mapSurjective,comap_map_eq,QuotientGroup.ker_mk'] at hh
  exact hh

lemma layer_congruence (V P L : Subgroup G) [V.Normal] (hv : MinimalLayer V)
    (hp : Nat.Prime r) (hP : IsPGroup r P) (hl : L ≤ centralizer (V : Set G))
    (hn : (P ⊔ L).Normal) (hne : ¬P ≤ centralizer (V : Set G)) :
    Nat.card V % r = 1 := by
  have he : V ⊓ centralizer ((P ⊔ L : Subgroup G) : Set G) = V ⊓ centralizer (P : Set G) := by
    refine le_antisymm (inf_le_inf_left _ (centralizer_le (show (P : Set G) ⊆
      ((P ⊔ L : Subgroup G) : Set G) from SetLike.coe_subset_coe.mpr le_sup_left))) (le_inf inf_le_left ?_)
    exact le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp inf_le_right)
      (hl.trans (centralizer_le (show ((V ⊓ centralizer (P : Set G) : Subgroup G) : Set G)
        ⊆ V from SetLike.coe_subset_coe.mpr inf_le_left))))
  have hz := hv.2 (V ⊓ centralizer ((P ⊔ L : Subgroup G) : Set G)) inferInstance inf_le_left
  rw [he] at hz
  have hh := mod_fixed_group V P hp hP
  rw [hz.resolve_right (fun e => hne (le_centralizer_iff.mp (inf_eq_left.mp e))),card_bot] at hh
  exact (show Nat.card V % r = 1 % r from hh).trans (Nat.mod_eq_of_lt hp.one_lt)

lemma actor_moves (V : Subgroup G) [V.Normal] (hr : r.Prime)
    (h : NormalAt r (G ⧸ V)) (h' : ¬ NormalAt r G) (P : Sylow r G) :
    ¬P.1 ≤ centralizer (V : Set G) := by
  have : Fact r.Prime := ⟨hr⟩
  intro he
  have hl := lift_sylow (QuotientGroup.mk'_surjective V) P h
  rw [QuotientGroup.ker_mk' V] at hl
  change normalizer (P.1 : Set G) ⊔ V = ⊤ at hl
  rw [sup_eq_left.mpr ((le_centralizer_iff.mp he).trans (centralizer_le_normalizer _))] at hl
  exact h' ((normalAt_iff hr P).mpr (normalizer_eq_top_iff.mp hl))

lemma no_normal_image (V : Subgroup G) [V.Normal] (hv : MinimalLayer V)
    (hs : s.Prime) (hdiv : s ∣ Nat.card V)
    (h : NormalAt s (G ⧸ centralizer (V : Set G))) :
    ¬ s ∣ (centralizer (V : Set G)).index := by
  have : Fact s.Prime := ⟨hs⟩
  let C := centralizer (V : Set G)
  let P : Sylow s G := default
  have hp : P.1 ≤ C := by
    by_contra he
    have hm := layer_congruence V P.1 C hv hs P.isPGroup le_rfl
      (lifted_normal C _ hs P rfl h) he
    exact zero_ne_one ((Nat.mod_eq_zero_of_dvd hdiv).symm.trans hm)
  exact fun hd => P.not_dvd_index (hd.trans (index_dvd_of_le hp))

end Kourovka2052.Phase2
