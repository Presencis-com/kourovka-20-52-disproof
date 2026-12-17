module

public import Kourovka2052.ChiefArrows

@[expose] public section

/-! Natural-number formulas for an abelian Hall kernel and its action records. -/

namespace Kourovka2052.Phase2

open Subgroup

inductive Record where
  | cyclic (m u v : ℕ)
  | split (i j m u x y v : ℕ)
  deriving DecidableEq, Repr

def Record.value (p q : ℕ) : Record → ℕ
  | .cyclic m u v => u + (q-1)/m*v
  | .split i j m u x y v => u + (p-1)/i*x + (p-1)/j*y + (p-1)^2/m*v

def indexOK (h u m v : ℕ) : Bool :=
  if m = 1 then decide (u = v) else
  decide (m ≤ u ∧ u ≤ m*v ∧ v+m*m-1 ≤ m*u) &&
    if Nat.Prime m then
      let f := (m*u-v)/(m*m-1)
      decide (2*(m*m-1) ∣ m*v-u ∧ (m*v = h → 0 < f ∧ f ∣ v))
    else true

abbrev Spectrum := ℕ → ℕ → Prop

inductive Extension (R : Spectrum) (p q h : ℕ) : Record → Prop
  | cyclic {m u v} (hm : m ∣ h ∧ m ∣ q-1) (hu : R h u) (hv : R (h/m) v)
      (he : indexOK h u m v = true) : Extension R p q h (.cyclic m u v)
  | split {i j m u x y v} (hs : q = p^2)
      (hi : i ∣ h ∧ i ∣ p-1) (hj : j ∣ h ∧ j ∣ p-1) (hij : i ≤ j)
      (hm : m ∣ h ∧ i ∣ m ∧ j ∣ m ∧ m ∣ i*j)
      (hu : R h u) (hx : R (h/i) x) (hy : R (h/j) y) (hv : R (h/m) v)
      (ei : indexOK h u i x = true) (ej : indexOK h u j y = true)
      (em : indexOK h u m v = true)
      (ex : indexOK (h/i) x (m/i) v = true)
      (ey : indexOK (h/j) y (m/j) v = true) :
      Extension R p q h (.split i j m u x y v)

lemma free_formula {h k q u m v : ℕ} (hh : 0 < h) (hm : m ∣ h) (hd : m ∣ q-1)
    (lift : h*k = h*u + (q-1)*((h/m)*v)) : k = u + (q-1)/m*v := by
  apply Nat.eq_of_mul_eq_mul_left hh
  rw [lift, mul_add, ← mul_assoc h]
  congr 1
  calc
    _ = (m*((q-1)/m))*((h/m)*v) := by rw [Nat.mul_div_cancel' hd]
    _ = (m*(h/m))*((q-1)/m)*v := by ring
    _ = _ := by rw [Nat.mul_div_cancel' hm]

lemma split_formula {h k p u i j m x y v : ℕ} (hh : 0 < h)
    (hi : i ∣ h) (hj : j ∣ h) (hm : m ∣ h)
    (di : i ∣ p-1) (dj : j ∣ p-1) (dm : m ∣ i*j)
    (lift : h*k = h*u + (p-1)*((h/i)*x) + (p-1)*((h/j)*y) + (p-1)^2*((h/m)*v)) :
    k = u + (p-1)/i*x + (p-1)/j*y + (p-1)^2/m*v := by
  have term (a b c : ℕ) (ha : a ∣ h) (hab : a ∣ b) :
      b*((h/a)*c) = h*(b/a*c) := by
    calc
      _ = (a*(b/a))*((h/a)*c) := by rw [Nat.mul_div_cancel' hab]
      _ = (a*(h/a))*(b/a*c) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' ha]
  have ds : m ∣ (p-1)^2 := by rw [sq]; exact dm.trans (mul_dvd_mul di dj)
  apply Nat.eq_of_mul_eq_mul_left hh
  rw [lift, term i _ x hi di, term j _ y hj dj, term m _ v hm ds]
  ring

lemma affine_product_bound {a b h g q s t r l m : ℕ}
    (ha : a*r^2*t ≤ h*(t+r^2-1)) (hb : b*r^2*t ≤ g*(t+r^2-1))
    (hg : h = m*g) (hl : l ≤ m) (hq : 1 ≤ q)
    (lift : s ≤ h*a + (q-1)*(g*b)) :
    s*r^2*t*l^2 ≤ h^2*(t+r^2-1)*(q+l^2-1) := by
  have hlg : g*l ≤ h := by rw [hg,mul_comm]; exact Nat.mul_le_mul_right _ hl
  have hsq := Nat.pow_le_pow_left hlg 2
  rw [mul_pow] at hsq
  calc
    _ ≤ (h*a + (q-1)*(g*b))*r^2*t*l^2 := by gcongr
    _ = h*(a*r^2*t)*l^2 + (q-1)*g*(b*r^2*t)*l^2 := by ring
    _ ≤ h*(h*(t+r^2-1))*l^2 + (q-1)*g*(g*(t+r^2-1))*l^2 := by gcongr
    _ = h^2*(t+r^2-1)*l^2 + (q-1)*(t+r^2-1)*(g^2*l^2) := by ring
    _ ≤ h^2*(t+r^2-1)*l^2 + (q-1)*(t+r^2-1)*h^2 := by gcongr
    _ = _ := by rw [show q+l^2-1 = q-1+l^2 by omega]; ring

end Kourovka2052.Phase2
