module

public import Kourovka2052.GroupBase

@[expose] public section

/-! Orbit sums give the automorphism bound without a linear representation.
Once an automorphism group fixes a subgroup of size p^i pointwise, each stabilizer
off that subgroup fixes at least p^(i+1) elements. -/

namespace Kourovka2052
open Subgroup MulAction

lemma orbitSum {K X : Type*} [Group K] [Finite K] [MulAction K X] [Finite X]
    (s : Set X) (hs : ∀ g : K, ∀ x ∈ s, g • x ∈ s) (d m : ℕ)
    (h : ∀ x ∈ s, d ∣ (stabilizer K x).index * m) :
    d ∣ Nat.card s * m := by
  classical
  let act : MulAction K s := {
    smul := fun g x => ⟨g • x.val, hs g x.val x.property⟩
    one_smul := fun x => Subtype.ext (one_smul K x.val)
    mul_smul := fun g k x => Subtype.ext (mul_smul g k x.val) }
  have he (x : s) : stabilizer K x = stabilizer K x.val := by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff]
    exact Subtype.ext_iff
  let _ := Fintype.ofFinite (Quotient (orbitRel K s))
  rw [Nat.card_congr (selfEquivSigmaOrbitsQuotientStabilizer K s), Nat.card_sigma,
    Finset.sum_mul]
  apply Finset.dvd_sum
  intro i _
  rw [he]
  exact h _ i.out.property

lemma autoFinite (D : Type*) [Group D] [Finite D] : Finite (MulAut D) :=
  Finite.of_injective (fun f : MulAut D => (f : D → D))
    (fun _ _ h => DFunLike.ext _ _ (congrFun h))

variable {D : Type*} [Group D]

def fixed (A : Subgroup (MulAut D)) : Subgroup D where
  carrier := {x | ∀ f ∈ A, f x = x}
  one_mem' := fun f _ => map_one f
  mul_mem' := fun {x y} hx hy f hf => by rw [map_mul, hx f hf, hy f hf]
  inv_mem' := fun {x} hx f hf => by rw [map_inv, hx f hf]

variable [Finite D] {p a : ℕ} [hp : Fact p.Prime]

lemma fixMore (hd : Nat.card D = p ^ a) {i : ℕ} (A : Subgroup (MulAut D))
    (F : Subgroup D) (hf : F ≤ fixed A) (hc : Nat.card F = p ^ i)
    (x : D) (hx : x ∉ F) :
    p ^ (i+1) ≤ Nat.card (fixed ((stabilizer A x).map A.subtype)) := by
  let B := (stabilizer A x).map A.subtype
  have hlt : F < fixed B := by
    refine lt_of_le_of_ne (fun y hy f h => ?_) ?_
    · obtain ⟨g, _, rfl⟩ := h
      exact hf hy g g.2
    · intro he
      apply hx
      rw [he]
      rintro f ⟨g, hg, rfl⟩
      exact mem_stabilizer_iff.mp hg
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp ((IsPGroup.of_card hd).to_subgroup (fixed B))
  have hlt' := card_lt_of_lt hlt
  rw [hc, hk] at hlt'
  change p ^ (i + 1) ≤ Nat.card (fixed B)
  rw [hk]
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mpr
    ((Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hlt')

lemma autoStrip (hd : Nat.card D = p ^ a) (k i : ℕ) (hi : i + k = a)
    (A : Subgroup (MulAut D)) (hf : p ^ i ≤ Nat.card (fixed A)) :
    Nat.card A ∣ strip (p^a) p i k := by
  have := autoFinite D
  induction k generalizing i A with
  | zero =>
    have he : fixed A = ⊤ := by
      apply eq_of_le_of_card_ge le_top
      rw [card_top, hd, ← hi, Nat.add_zero]
      exact hf
    have ha : A = ⊥ := by
      apply le_bot_iff.mp
      intro f h
      change f = 1
      exact DFunLike.ext _ _ fun x => (show x ∈ fixed A by rw [he]; exact mem_top x) f h
    rw [ha, card_bot]
    exact one_dvd _
  | succ k ih =>
    obtain ⟨F, hF, hc⟩ := Sylow.exists_subgroup_le_card_pow_prime_of_le_card hp.out
      (IsPGroup.of_card hd) hf
    have hs (g : A) (x : D) (hx : x ∈ (F : Set D)ᶜ) : g • x ∈ (F : Set D)ᶜ := by
      intro hh
      have he : g • x = x := g.val.injective (hF hh g.val g.2)
      exact hx (he ▸ (show g • x ∈ F from hh))
    let t : Set D := (F : Set D)ᶜ
    have hcard : Nat.card t = p^a - p^i := by
      change ((F : Set D)ᶜ).ncard = _
      rw [Set.ncard_compl, ← Nat.card_coe_set_eq, hd]
      change p^a - Nat.card F = _
      rw [hc]
    rw [strip, ← hcard]
    apply orbitSum _ hs
    intro x hx
    have hb := ih (i+1) (by omega) _ (fixMore hd A F hF hc x hx)
    rw [card_subtype] at hb
    rw [← (stabilizer A x).index_mul_card]
    exact mul_dvd_mul_left _ hb

lemma autoWeight (hd : Nat.card D = p ^ a) : Nat.card (MulAut D) ∣ weight p a := by
  have h := autoStrip hd a 0 (zero_add a) ⊤ (by rw [pow_zero]; exact Nat.card_pos)
  rw [card_top] at h
  exact h

lemma autoRefined (hd : Nat.card D = p ^ a) (ha : 0 < a) (hn : ¬ IsMulCommutative D) :
    ∃ z < a, 0 < z ∧ Nat.card (MulAut D) ∣ refined p a z := by
  have := autoFinite D
  obtain ⟨z, hz, hc⟩ := IsPGroup.card_center_eq_prime_pow hd ha
  have ht := card_lt_of_lt (lt_top_iff_ne_top.mpr
    (show center D ≠ ⊤ from mt center_eq_top_iff.mp hn))
  rw [card_top, hc, hd] at ht
  refine ⟨z, (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp ht, hz, ?_⟩
  let A : Subgroup (MulAut D) := ⊤
  let s : Set D := (center D : Set D) \ {1}
  have hs (g : A) (x : D) (hx : x ∈ s) : g • x ∈ s := by
    refine ⟨characteristic_iff_le_comap.mp centerCharacteristic g.val hx.1, ?_⟩
    intro e
    change g.val x = 1 at e
    exact hx.2 (g.val.injective (e.trans (map_one g.val).symm))
  have hcard : Nat.card s = p^z - 1 := by
    change ((center D : Set D) \ {1}).ncard = _
    rw [Set.ncard_sdiff (show ({1} : Set D) ⊆ (center D : Set D) from
        Set.singleton_subset_iff.mpr (center D).one_mem),
      Set.ncard_singleton, ← Nat.card_coe_set_eq]
    change Nat.card (center D) - 1 = _
    rw [hc]
  rw [refined, ← hcard, ← card_top (G := MulAut D)]
  apply orbitSum s hs
  intro x hx
  have he := fixMore hd (i := 0) A ⊥ bot_le (by rw [card_bot, pow_zero]) x hx.2
  have hb := autoStrip hd (a-1) 1 (by omega) _ he
  rw [card_subtype] at hb
  rw [← (stabilizer A x).index_mul_card]
  exact mul_dvd_mul_left _ hb

end Kourovka2052
