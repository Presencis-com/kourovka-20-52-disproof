module

public import Mathlib

@[expose] public section

/-! Numerical consequences of a least counterexample. All quantifiers here range over
ordinary natural numbers. The checker will supply the finite ranges. -/

namespace Kourovka2052

structure Factor where
  p : ℕ
  a : ℕ

def Factor.q (x : Factor) := x.p ^ x.a

def Factor.floor (x : Factor) := if x.a = 1 then x.p else 2 * x.p

def Factor.Real (x : Factor) (n : ℕ) : Prop :=
  x.p.Prime ∧ x.p ∣ n ∧ x.a = n.factorization x.p

def strip (q p i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (q - p ^ i) * strip q p (i+1) k

def weight (p a : ℕ) := strip (p^a) p 0 a

def refined (p a z : ℕ) := (p^z - 1) * strip (p^a) p 1 (a-1)

def basicCount (p h v : ℕ) : Prop :=
  v ∣ h ∧ v % p = 1 ∧ v ≠ 15 ∧ v ≠ 21

def fullCount (n : ℕ) (b : ℕ → ℕ) (x : Factor) (h v : ℕ) : Prop :=
  basicCount x.p h v ∧ v < b x.p ∧ h / v ∣ n / b x.p

def localOrder (n : ℕ) (b : ℕ → ℕ) (h : ℕ) : Prop :=
  h ∣ n ∧ ∀ x : Factor, x.Real n →
    h * x.floor ≤ n ∧ (x.q ∣ h → ∃ v, fullCount n b x h v)

def obstruction (n : ℕ) (x : Factor) : Prop :=
  ∃ i < x.a, ∃ v, v ∣ n ∧ 1 < v ∧ v % x.p = 1 ∧ v ∣ weight x.p i

def outer (n : ℕ) (b : ℕ → ℕ) (x : Factor) (w : ℕ) : Prop :=
  Nat.gcd (n / b x.p / x.q) w ≠ 1

def pairWitness (n : ℕ) (b : ℕ → ℕ) (x : Factor) (abelian : Prop) : Prop :=
  x.q ∣ b x.p - 1 ∨
  ∃ h v, localOrder n b h ∧ basicCount x.p h v ∧ 1 < v ∧
    (x.q ∣ h → fullCount n b x h v) ∧
    x.q * x.p ∣ h * (b x.p - 1) ∧
    n * v * (v - 1) ≤ h * b x.p * (b x.p - 1) ∧ (abelian → x.q ∣ h)

structure Model (n : ℕ) (b : ℕ → ℕ) : Prop where
  nontrivial : 1 < n
  odd : n % 2 = 1
  bound : n ≤ 442368
  choices : ∀ x : Factor, x.Real n →
    1 < b x.p ∧ b x.p ∣ n ∧ b x.p % x.p = 1 ∧
    (x.a ≤ 2 → Nat.gcd (n / b x.p) (x.q - 1) ≠ 1) ∧
    localOrder n b (n / b x.p)
  fusionPairs : ∀ x : Factor, x.Real n →
    ∃ ab : Prop, pairWitness n b x ab ∧
      (¬ obstruction n x → outer n b x (weight x.p x.a) ∧
        (¬ ab → ∃ z < x.a, 0 < z ∧ outer n b x (refined x.p x.a z)))
  central : ∀ x y : Factor, x.Real n → y.Real n → x.a = 2 → y.a = 1 →
    x.p ≠ y.p → x.p ∣ n / b y.p → ¬ x.p ∣ y.p - 1 →
    ∃ h, localOrder n b h ∧ x.q * y.p ∣ h
  exceptional : n = 204525 → b 3 = 505 → b 5 = 101 → b 101 = 405 → False

lemma Factor.Real.pos {x : Factor} {n : ℕ} (h : x.Real n) (hn : n ≠ 0) : 0 < x.a := by
  rw [h.2.2]
  exact h.1.factorization_pos_of_dvd hn h.2.1

lemma Factor.Real.dvd {x : Factor} {n : ℕ} (h : x.Real n) : x.q ∣ n := by
  unfold Factor.q
  rw [h.2.2]
  exact Nat.ordProj_dvd n x.p

end Kourovka2052
