module

public import Kourovka2052.Model

@[expose] public section

/-! Reflection for a simultaneous tuple. The divisor list only needs to be complete.
All the rejection tests are necessary conditions in Model. -/

namespace Kourovka2052

structure Row where
  x : Factor
  b : ℕ

def Row.Real (r : Row) (n : ℕ) (b : ℕ → ℕ) : Prop := r.x.Real n ∧ r.b = b r.x.p

def Covers (ds : List ℕ) (n : ℕ) := ∀ d, d ∣ n → d ∈ ds

def GoodRows (rs : List Row) (n : ℕ) (b : ℕ → ℕ) := ∀ r ∈ rs, Row.Real r n b

def basic (p h v : ℕ) : Bool :=
  decide (v ∣ h ∧ v % p = 1 ∧ v ≠ 15 ∧ v ≠ 21)

def full (n : ℕ) (r : Row) (h v : ℕ) : Bool :=
  basic r.x.p h v && decide (v < r.b ∧ h / v ∣ n / r.b)

def possible (n : ℕ) (ds : List ℕ) (rs : List Row) (h : ℕ) : Bool :=
  rs.all fun r =>
    decide (h * r.x.floor ≤ n) &&
    (decide (¬ r.x.q ∣ h) || ds.any (full n r h))

def obstruct (n : ℕ) (ds : List ℕ) (x : Factor) : Bool :=
  (List.range x.a).any fun i =>
    ds.any fun v => decide (1 < v ∧ v % x.p = 1 ∧ v ∣ n ∧ v ∣ weight x.p i)

def outside (n : ℕ) (r : Row) (w : ℕ) : Bool :=
  decide (Nat.gcd (n / r.b / r.x.q) w ≠ 1)

def mayNoncommute (n : ℕ) (ds : List ℕ) (r : Row) : Bool :=
  obstruct n ds r.x || (List.range r.x.a).any fun z =>
    decide (0 < z) && outside n r (refined r.x.p r.x.a z)

def pairs (n : ℕ) (ds : List ℕ) (rs : List Row) (r : Row) : Bool :=
  decide (r.x.q ∣ r.b - 1) || ds.any fun h =>
    decide (r.x.q * r.x.p ∣ h * (r.b - 1)) &&
    (decide (r.x.q ∣ h) || mayNoncommute n ds r) &&
    (ds.any fun v =>
      decide (1 < v) && basic r.x.p h v &&
      decide (n * v * (v - 1) ≤ h * r.b * (r.b - 1)) &&
      (decide (¬ r.x.q ∣ h) || full n r h v)) &&
    possible n ds rs h

def centralTest (n : ℕ) (ds : List ℕ) (rs : List Row) (r t : Row) : Bool :=
  decide (¬ (r.x.a = 2 ∧ t.x.a = 1 ∧ r.x.p ≠ t.x.p ∧ r.x.p ∣ n / t.b ∧
      ¬ r.x.p ∣ t.x.p - 1)) ||
  ds.any fun h => decide (r.x.q * t.x.p ∣ h) && possible n ds rs h

def hasCount (rs : List Row) (p v : ℕ) : Bool :=
  rs.any fun r => decide (r.x.p = p ∧ r.b = v)

def shortCertPasses (n : ℕ) (ds : List ℕ) (rs : List Row) : Bool :=
  (rs.all fun r => possible n ds rs (n / r.b)) &&
  (rs.all fun r => pairs n ds rs r) &&
  (rs.all fun r => obstruct n ds r.x || outside n r (weight r.x.p r.x.a)) &&
  (rs.all fun r => rs.all (centralTest n ds rs r)) &&
  !(decide (n = 204525) && hasCount rs 3 505 && hasCount rs 5 101 && hasCount rs 101 405)

variable {n h v : ℕ} {b : ℕ → ℕ} {ds : List ℕ} {rs : List Row} {r : Row}

lemma full_ok (hr : r.Real n b) (hv : fullCount n b r.x h v) : full n r h v = true := by
  unfold full basic
  rw [hr.2, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact hv

lemma possible_ok (cov : Covers ds n) (good : GoodRows rs n b) (hh : localOrder n b h) :
    possible n ds rs h = true := by
  apply List.all_eq_true.mpr
  intro t ht
  have ht' := good t ht
  obtain ⟨hl, hv⟩ := hh.2 t.x ht'.1
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hl, Bool.or_eq_true_iff.mpr ?_⟩
  by_cases he : t.x.q ∣ h
  · obtain ⟨v, hV⟩ := hv he
    exact Or.inr (List.any_eq_true.mpr ⟨v, cov v (hV.1.1.trans hh.1), full_ok ht' hV⟩)
  exact Or.inl (decide_eq_true he)

lemma obstruct_ok {x : Factor} (cov : Covers ds n) (ho : obstruction n x) :
    obstruct n ds x = true := by
  obtain ⟨i,hi,v,hd,hv,hm,hw⟩ := ho
  exact List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, List.any_eq_true.mpr
    ⟨v, cov v hd, decide_eq_true ⟨hv,hm,hd,hw⟩⟩⟩

lemma outside_ok {w : ℕ} (hr : r.Real n b) (ho : outer n b r.x w) :
    outside n r w = true := by
  unfold outside
  rw [hr.2]
  exact decide_eq_true ho

lemma pairs_ok (M : Model n b) (cov : Covers ds n) (good : GoodRows rs n b)
    (hr : r.Real n b) : pairs n ds rs r = true := by
  obtain ⟨ab,hp,ho⟩ := M.fusionPairs _ hr.1
  apply Bool.or_eq_true_iff.mpr
  rcases hp with hd | ⟨h,v,hh,hv,hv',hf,hd,hl,ha⟩
  · exact Or.inl (decide_eq_true (hr.2.symm ▸ hd))
  right
  refine List.any_eq_true.mpr ⟨h, cov h hh.1, ?_⟩
  simp only [basic, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine ⟨⟨⟨by rw [hr.2]; exact hd, ?_⟩, v, cov v (hv.1.trans hh.1),
    ⟨⟨hv', hv⟩, by rw [hr.2]; exact hl⟩, ?_⟩, possible_ok cov good hh⟩
  · by_cases hc : ab
    · exact Or.inl (ha hc)
    right
    apply Bool.or_eq_true_iff.mpr
    by_cases hobs : obstruction n r.x
    · exact Or.inl (obstruct_ok cov hobs)
    obtain ⟨z,hz,hz',hw⟩ := (ho hobs).2 hc
    exact Or.inr (List.any_eq_true.mpr ⟨z, List.mem_range.mpr hz,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hz', outside_ok hr hw⟩⟩)
  by_cases hq : r.x.q ∣ h
  · exact Or.inr (full_ok hr (hf hq))
  exact Or.inl hq

lemma central_ok (M : Model n b) (cov : Covers ds n) (good : GoodRows rs n b)
    {t : Row} (hr : r.Real n b) (ht : t.Real n b) : centralTest n ds rs r t = true := by
  apply Bool.or_eq_true_iff.mpr
  by_cases h : r.x.a = 2 ∧ t.x.a = 1 ∧ r.x.p ≠ t.x.p ∧ r.x.p ∣ n / t.b ∧
      ¬ r.x.p ∣ t.x.p - 1
  · obtain ⟨ha,hb,he,hd,hp⟩ := h
    rw [ht.2] at hd
    obtain ⟨k,hk,hkt⟩ := M.central _ _ hr.1 ht.1 ha hb he hd hp
    exact Or.inr (List.any_eq_true.mpr ⟨k, cov k hk.1, Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hkt, possible_ok cov good hk⟩⟩)
  exact Or.inl (decide_eq_true h)

lemma readCount (good : GoodRows rs n b) {p v : ℕ} (h : hasCount rs p v = true) :
    b p = v := by
  obtain ⟨r,hr,hv⟩ := List.any_eq_true.mp h
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true hv
  exact (good r hr).2.symm

theorem passes (M : Model n b) (cov : Covers ds n) (good : GoodRows rs n b) :
    shortCertPasses n ds rs = true := by
  unfold shortCertPasses
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨?_, fun r hr => pairs_ok M cov good (good r hr)⟩, ?_⟩,
    fun r hr t ht => central_ok M cov good (good r hr) (good t ht)⟩, ?_⟩
  · intro r hr
    rw [(good r hr).2]
    exact possible_ok cov good (M.choices r.x (good r hr).1).2.2.2.2
  · intro r hr
    by_cases h : obstruction n r.x
    · exact Or.inl (obstruct_ok cov h)
    exact Or.inr (outside_ok (good r hr) ((M.fusionPairs _ (good r hr).1).choose_spec.2 h).1)
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨e, h3⟩, h5⟩, h101⟩ := h
  exact M.exceptional e (readCount good h3) (readCount good h5) (readCount good h101)

def choice (n : ℕ) (fs : List Factor) (x : Factor) (v : ℕ) : Bool :=
  decide (1 < v ∧ v % x.p = 1 ∧ (x.a ≤ 2 → Nat.gcd (n / v) (x.q - 1) ≠ 1)) &&
    fs.all fun y => decide (n / v * y.floor ≤ n)

def tuples (n : ℕ) (ds : List ℕ) (fs : List Factor) : List Factor → List Row → Bool
  | [], rs => shortCertPasses n ds rs
  | x :: xs, rs => ds.any fun v =>
      choice n fs x v && tuples n ds fs xs (⟨x,v⟩ :: rs)

lemma tuples_ok (M : Model n b) (cov : Covers ds n) {fs : List Factor}
    (hf : ∀ x ∈ fs, Factor.Real x n) (xs : List Factor) (hs : ∀ x ∈ xs, Factor.Real x n)
    (good : GoodRows rs n b) : tuples n ds fs xs rs = true := by
  induction xs generalizing rs with
  | nil => exact passes M cov good
  | cons x xs ih =>
    have hx := hs x List.mem_cons_self
    obtain ⟨hv,hd,hm,hg,hl⟩ := M.choices x hx
    rw [tuples]
    refine List.any_eq_true.mpr ⟨b x.p, cov _ hd, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
    · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hv,hm,hg⟩,
        List.all_eq_true.mpr fun y hy => decide_eq_true (hl.2 y (hf y hy)).1⟩
    apply ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hx,rfl⟩
    exact good r hr

end Kourovka2052
