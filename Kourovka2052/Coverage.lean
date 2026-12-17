module

public import Kourovka2052.CertChecker

@[expose] public section

/-! Ascending prime powers, with product and divisor coverage maintained at every step.
A prime witnessing the small-Sylow test divides p-1 or p+1 and is strictly smaller
than p. Thus we can test the prefix before enumerating any larger prime. -/

namespace Kourovka2052

variable {n : ℕ} {b : ℕ → ℕ}

lemma Model.oddDiv (M : Model n b) {d : ℕ} (h : d ∣ n) : d % 2 = 1 :=
  Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr M.odd) h)

lemma Model.sizeBound (M : Model n b) {p : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    p * (2*p + 1) ≤ n := by
  obtain ⟨h1,h2,h3,_⟩ := M.choices ⟨p,n.factorization p⟩ ⟨hp,hd,rfl⟩
  change 1 < b p at h1
  change b p ∣ n at h2
  change b p % p = 1 at h3
  have he := Nat.mod_add_div (b p) p
  rw [h3] at he
  have hk : 2 ≤ b p / p := by
    by_contra! hlt
    have hv := M.oddDiv h2
    have hu := M.oddDiv hd
    cases hq : b p / p with
    | zero => rw [hq, mul_zero] at he; omega
    | succ k =>
      cases k with
      | zero => simp only [hq, Nat.zero_add, mul_one] at he; omega
      | succ m => omega
  have hc : p.Coprime (b p) := hp.coprime_iff_not_dvd.mpr fun h =>
    zero_ne_one ((Nat.mod_eq_zero_of_dvd h).symm.trans h3)
  have hl := Nat.le_of_dvd (show 0 < n from by have := M.nontrivial; omega)
    (hc.mul_dvd_of_dvd_of_dvd hd h2)
  have lower := Nat.mul_le_mul_left p hk
  rw [mul_comm p 2] at lower
  exact (Nat.mul_le_mul_left p (show 2*p+1 ≤ b p by omega)).trans hl

lemma Model.smooth (M : Model n b) {p : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    3 ≤ p ∧ p ≤ 467 := by
  have hh := M.oddDiv hd
  have h2 := hp.two_le
  have hu := (M.sizeBound hp hd).trans M.bound
  have he : p < 471 := by
    by_contra! hl
    exact (show 442368 < 471 * (2*471+1) by decide).not_ge
      ((Nat.mul_le_mul hl (show 2*471+1 ≤ 2*p+1 by omega)).trans hu)
  have hn : p ≠ 469 := by
    intro h; rw [h] at hp
    have := hp.eq_one_or_self_of_dvd 7 (by decide)
    omega
  omega

lemma Model.early (M : Model n b) {m t p a : ℕ} (he : n = m*t)
    (hx : (Factor.mk p a).Real n)
    (hmin : ∀ r, Nat.Prime r → r ∣ t → p ≤ r)
    (ha : a ≤ 2) : Nat.gcd m (p^a - 1) ≠ 1 := by
  have hp : p.Prime := hx.1
  have hp' := (M.smooth hp hx.2.1).1
  have hn : n ≠ 0 := by have := M.nontrivial; omega
  have hpos : 0 < a := hx.pos hn
  obtain ⟨_,hd,_,hg,_⟩ := M.choices _ hx
  have hc : ¬ Nat.Coprime (n / b p) (p^a-1) := hg ha
  obtain ⟨r,hr,hrn,hrd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hdiv := hrn.trans (Nat.div_dvd_of_dvd hd)
  have hro := M.oddDiv hdiv
  have hpo := M.oddDiv hx.2.1
  change p % 2 = 1 at hpo
  have hlt : r < p := by
    rcases show a = 1 ∨ a = 2 by omega with e | e
    · rw [e, pow_one] at hrd
      have := Nat.le_of_dvd (by omega : 0 < p - 1) hrd
      omega
    rw [e, show p^2 - 1 = (p-1)*(p+1) by
      zify [show 1 ≤ p^2 by nlinarith, show 1 ≤ p by omega]; ring] at hrd
    rcases hr.dvd_mul.mp hrd with h | h
    · have := Nat.le_of_dvd (by omega : 0 < p - 1) h
      omega
    have hle := Nat.le_of_dvd (by omega : 0 < p + 1) h
    have hne : r ≠ p := by
      intro e'
      subst r
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp h)
    omega
  rw [he] at hdiv
  have hrm := (hr.dvd_mul.mp hdiv).resolve_right (fun h => hlt.not_ge (hmin _ hr h))
  exact fun h => hr.not_dvd_one (h ▸ Nat.dvd_gcd hrm hrd)

def extendDivs (ds : List ℕ) (p a : ℕ) : List ℕ :=
  (List.range (a+1)).flatMap fun j => ds.map fun d => d * p^j

lemma coverMore {m p a : ℕ} {ds : List ℕ} (cov : Covers ds m) (hp : p.Prime) :
    Covers (extendDivs ds p a) (m * p^a) := by
  intro d hd
  obtain ⟨c,e,hc,he,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp he
  exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj),
    List.mem_map.mpr ⟨c,cov _ hc,rfl⟩⟩

def finish (lo hi m : ℕ) (fs : List Factor) (ds : List ℕ) : Bool :=
  decide (1 < m ∧ lo ≤ m ∧ m < hi) &&
  (fs.all fun x => decide (x.p * (2*x.p+1) ≤ m)) && tuples m ds fs fs []

def scan (lo hi : ℕ) : List ℕ → ℕ → List Factor → List ℕ → Bool
  | [], m, fs, ds => finish lo hi m fs ds
  | p :: ps, m, fs, ds =>
    if m*p ≥ hi then finish lo hi m fs ds else
    scan lo hi ps m fs ds ||
      (List.range 11).any fun j =>
        let a := j+1
        let q := p^a
        decide (m*q < hi ∧ (a ≤ 2 → Nat.gcd m (q-1) ≠ 1)) &&
        scan lo hi ps (m*q) (⟨p,a⟩::fs) (extendDivs ds p a)

variable {lo hi : ℕ}

lemma finish_ok (M : Model n b) (hl : lo ≤ n) (hh : n < hi)
    {fs : List Factor} {ds : List ℕ} (hf : ∀ x ∈ fs, Factor.Real x n) (hc : Covers ds n) :
    finish lo hi n fs ds = true := by
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true ⟨M.nontrivial,hl,hh⟩, ?_⟩, tuples_ok M hc hf fs hf ?_⟩
  · exact List.all_eq_true.mpr fun x hx =>
      decide_eq_true (M.sizeBound (hf x hx).1 (hf x hx).2.1)
  exact fun r hr => (List.not_mem_nil hr).elim

theorem scan_ok (M : Model n b) (hl : lo ≤ n) (hh : n < hi)
    (ps : List ℕ) (sorted : ps.Pairwise (· < ·)) (primes : ∀ p ∈ ps, Nat.Prime p)
    (m t : ℕ) (fs : List Factor) (ds : List ℕ) (he : n = m*t)
    (remaining : ∀ r, Nat.Prime r → r ∣ t → r ∈ ps ∧ ¬ r ∣ m)
    (hf : ∀ x ∈ fs, Factor.Real x n) (hc : Covers ds m) :
    scan lo hi ps m fs ds = true := by
  have hn : n ≠ 0 := by have := M.nontrivial; omega
  induction ps generalizing m t fs ds with
  | nil =>
    have ht := Nat.eq_one_iff_not_exists_prime_dvd.mpr
      (fun r hr hd => List.not_mem_nil (remaining r hr hd).1)
    rw [ht, mul_one] at he
    subst m
    exact finish_ok M hl hh hf hc
  | cons p ps ih =>
    obtain ⟨hmin,hs⟩ := List.pairwise_cons.mp sorted
    have hp := primes p List.mem_cons_self
    have hps (r : ℕ) (hr : r ∈ ps) := primes r (List.mem_cons_of_mem _ hr)
    have least (r : ℕ) (hr : r.Prime) (hd : r ∣ t) : p ≤ r := by
      rcases List.mem_cons.mp (remaining r hr hd).1 with e | e
      · exact e.ge
      exact (hmin _ e).le
    rw [scan]
    split
    next hcut =>
      have ht : t = 1 := by
        apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
        intro r hr hd
        have ht : 0 < t := Nat.pos_of_ne_zero (fun h => hn (by rw [he,h,mul_zero]))
        exact hcut.not_gt ((Nat.mul_le_mul_left m
          ((least r hr hd).trans (Nat.le_of_dvd ht hd))).trans_lt (he ▸ hh))
      rw [ht,mul_one] at he
      subst m
      exact finish_ok M hl hh hf hc
    next =>
      apply Bool.or_eq_true_iff.mpr
      by_cases hd : p ∣ t
      · right
        have hpn : p ∣ n := he.symm ▸ dvd_mul_of_dvd_right hd m
        let a := n.factorization p
        have hx : (Factor.mk p a).Real n := ⟨hp,hpn,rfl⟩
        have ha : 0 < a := hx.pos hn
        have hq : p^a ∣ n := hx.dvd
        have hmax : a < 12 := by
          by_contra! ha'
          have h3 := (M.smooth hp hpn).1
          exact (show 442368 < 3^12 by decide).not_ge
            (((Nat.pow_le_pow_left h3 12).trans
              ((Nat.pow_le_pow_iff_right hp.one_lt).mpr ha')).trans
              ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hq).trans M.bound))
        have hpm := (remaining _ hp hd).2
        have ht : p^a ∣ t := (hp.coprime_pow_of_not_dvd hpm).symm.dvd_of_dvd_mul_left
          (show p^a ∣ m*t from he ▸ hq)
        obtain ⟨u,hu⟩ := ht
        have he' : n = (m*p^a)*u := by rw [he, hu, mul_assoc]
        have hbound : m*p^a < hi := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
          (show m*p^a ∣ n from ⟨u,he'⟩)).trans_lt hh
        have rem' (r : ℕ) (hr : r.Prime) (hu' : r ∣ u) : r ∈ ps ∧ ¬r ∣ m*p^a := by
          have ht' : r ∣ t := by rw [hu]; exact dvd_mul_of_dvd_right hu' _
          obtain ⟨hm,hnd⟩ := remaining r hr ht'
          have hne : r ≠ p := by
            intro e
            subst r
            apply Nat.pow_succ_factorization_not_dvd hn hp
            rw [pow_succ]
            change p^a * p ∣ n
            exact (mul_dvd_mul_left _ hu').trans (show p^a * u ∣ n by
              rw [he, hu]; exact dvd_mul_left _ _)
          exact ⟨(List.mem_cons.mp hm).resolve_left hne, hr.not_dvd_mul hnd
            (fun h => hne (Nat.prime_eq_prime_of_dvd_pow hr hp h))⟩
        refine List.any_eq_true.mpr ⟨a-1, List.mem_range.mpr (by omega), ?_⟩
        simp only [Nat.sub_add_cancel ha]
        refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true
          ⟨hbound, M.early he hx least⟩, ih hs hps _ _ _ _ he' rem' ?_ (coverMore hc hp)⟩
        intro x h
        rcases List.mem_cons.mp h with rfl | h
        · exact hx
        exact hf x h
      left
      refine ih hs hps m t fs ds he ?_ hf hc
      intro r hr hrt
      obtain ⟨hmem,hnm⟩ := remaining r hr hrt
      exact ⟨(List.mem_cons.mp hmem).resolve_left (fun e => hd (e ▸ hrt)),hnm⟩

end Kourovka2052
