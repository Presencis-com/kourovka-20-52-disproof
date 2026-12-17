module

public import Kourovka2052.PrimeRuns

@[expose] public section

/-! Bottom-up class number certificates. Lookups outside the table use the whole
interval. Every smaller order is checked against the same immutable table. -/

namespace Kourovka2052.Phase2

abbrev Trace := ℕ → ℕ → ℕ → Record → Prop

structure Laws (R : Spectrum) (A : Trace) : Prop where
  size : ∀ {n k}, R n k → 0 < k ∧ k ≤ n
  cap : ∀ {n k r}, R n k → PrimeFloor r n → k = n ∨ k*r^3 ≤ n*(r^2+r-1)
  prime : ∀ {n k}, R n k → 1 < n →
    ∃ r v, Nat.Prime r ∧ r ∣ n ∧ R (n/r) v ∧ indexOK n k r v = true
  direct : ∀ {n k} {x : Factor}, R n k → x.Real n → NoOut n k x.p → NoIn n k x.p →
    ∃ a b, R x.q a ∧ R (n/x.q) b ∧ k = a*b ∧ (x.a ≤ 2 → a = x.q)
  action : ∀ {n k} {x : Factor}, R n k → x.Real n → NoOut n k x.p → x.a ≤ 2 →
    ∃ z, Extension R x.p x.q (n/x.q) z ∧ k = z.value x.p x.q ∧ A n k x.p z

def gate (b c : Bool) := !b || c

lemma enter {b c : Bool} (h : gate b c = true) (hb : b = true) : c = true := by
  simpa only [gate,hb,Bool.not_true,Bool.false_or] using h

def pick (ds : List ℕ) (n : ℕ) := ds.filter fun d => decide (d ∣ n)

def options (T : ℕ → List ℕ) (h u i : ℕ) :=
  if i = 1 then [u] else (T (h/i)).filter fun x => indexOK h u i x

def scanFree (ds : List ℕ) (T : ℕ → List ℕ) (q h target : ℕ) (ok : Record → Bool) :=
  (pick ds (Nat.gcd h (q-1))).all fun m =>
    gate (decide (target ≤ h + (q-1)/m*(h/m))) <|
    (T h).all fun u =>
      gate (decide (target ≤ u + (q-1)/m*(h/m))) <|
      (options T h u m).all fun v => ok (.cyclic m u v)

def scanLines (ds : List ℕ) (T : ℕ → List ℕ) (p h target : ℕ) (ok : Record → Bool) :=
  let proj := pick ds (Nat.gcd h (p-1))
  proj.all fun i => proj.all fun j =>
    gate (decide (i ≤ j)) <|
    (pick ds (Nat.gcd h (i*j))).all fun m =>
    gate (decide (i ∣ m ∧ j ∣ m ∧
      target ≤ h + (p-1)/i*(h/i) + (p-1)/j*(h/j) + (p-1)^2/m*(h/m))) <|
    (T h).all fun u =>
    (options T h u i).all fun x =>
    (options T h u j).all fun y =>
    gate (decide (target ≤ u + (p-1)/i*x + (p-1)/j*y + (p-1)^2/m*(h/m))) <|
    (options T h u m).all fun v =>
    gate (indexOK (h/i) x (m/i) v && indexOK (h/j) y (m/j) v) (ok (.split i j m u x y v))

def scanAction (ds : List ℕ) (T : ℕ → List ℕ) (p q h target : ℕ) (ok : Record → Bool) :=
  scanFree ds T q h target ok && gate (decide (q = p^2)) (scanLines ds T p h target ok)

variable {R : Spectrum} {A : Trace}

def Contains (R : Spectrum) (T : ℕ → List ℕ) := ∀ {n k}, R n k → k ∈ T n

lemma action_sound {T ds p q h n target ok z} (laws : Laws R A) (hc : Contains R T)
    (cov : Covers ds n) (hd : h ∣ n) (hz : Extension R p q h z)
    (ht : target ≤ Record.value p q z) (hs : scanAction ds T p q h target ok = true) :
    ok z = true := by
  have mem {a b} (ha : a ∣ h) (hb : a ∣ b) : a ∈ pick ds (Nat.gcd h b) :=
    List.mem_filter.mpr ⟨cov _ (ha.trans hd),decide_eq_true (Nat.dvd_gcd ha hb)⟩
  have op {a b c d} (h' : R (a/c) d) (he : indexOK a b c d = true) :
      d ∈ options T a b c := by
    unfold options
    split
    next e =>
      subst c
      have eq : b = d := of_decide_eq_true he
      exact List.mem_singleton.mpr eq.symm
    exact List.mem_filter.mpr ⟨hc h',he⟩
  obtain ⟨hf,hl⟩ := Bool.and_eq_true_iff.mp hs
  cases hz with
  | cyclic hm hu hv he =>
    rw [Record.value] at ht
    have hu' := (laws.size hu).2
    have hv' := (laws.size hv).2
    have h₁ := List.all_eq_true.mp hf _ (mem hm.1 hm.2)
    have h₂ := enter h₁ (decide_eq_true (ht.trans (by gcongr)))
    have h₃ := List.all_eq_true.mp h₂ _ (hc hu)
    exact List.all_eq_true.mp (enter h₃ (decide_eq_true (ht.trans (by gcongr)))) _ (op hv he)
  | split hs hi hj hij hm hu hx hy hv ei ej em ex ey =>
    rw [Record.value] at ht
    have hu' := (laws.size hu).2
    have hx' := (laws.size hx).2
    have hy' := (laws.size hy).2
    have hv' := (laws.size hv).2
    have h₁ := List.all_eq_true.mp (enter hl (decide_eq_true hs)) _ (mem hi.1 hi.2)
    have h₂ := enter (List.all_eq_true.mp h₁ _ (mem hj.1 hj.2)) (decide_eq_true hij)
    have h₃ := List.all_eq_true.mp h₂ _ (mem hm.1 hm.2.2.2)
    have h₄ := enter h₃ (decide_eq_true ⟨hm.2.1,hm.2.2.1,ht.trans (by gcongr)⟩)
    have h₅ := List.all_eq_true.mp h₄ _ (hc hu)
    have h₆ := List.all_eq_true.mp h₅ _ (op hx ei)
    have h₇ := List.all_eq_true.mp h₆ _ (op hy ej)
    have h₈ := enter h₇ (decide_eq_true (ht.trans (by gcongr)))
    exact enter (List.all_eq_true.mp h₈ _ (op hv em)) (Bool.and_eq_true_iff.mpr ⟨ex,ey⟩)

def scanPrime (ds : List ℕ) (T : ℕ → List ℕ) (n r : ℕ) (ok : ℕ → Bool) (runs : RunTest) :=
  (T (n/r)).all fun v =>
    if r*v = n then
      (pick ds v).all fun f =>
        let k := (v+(r*r-1)*f)/r
        gate (indexOK n k r v) (ok k)
    else runs (r*v) (2*(r*r-1)) ((v-1)/(2*r))

lemma prime_sound {T ds n r v k ok runs} (hc : Contains R T) (hrun : RunSound ok runs)
    (cov : Covers ds n) (hr : Nat.Prime r) (hv : R (n/r) v)
    (he : indexOK n k r v = true) (h : scanPrime ds T n r ok runs = true) : ok k = true := by
  have hs := List.all_eq_true.mp h _ (hc hv)
  have h1 := hr.one_lt
  have hq : 0 < r*r-1 := Nat.sub_pos_of_lt (by nlinarith)
  have ht := he
  unfold indexOK at ht
  rw [ite_eq_right h1.ne',ite_eq_left hr,Bool.and_eq_true_iff] at ht
  obtain ⟨hmin,hk,hl⟩ := of_decide_eq_true ht.1
  obtain ⟨⟨t,et⟩,hf⟩ := of_decide_eq_true ht.2
  have ee : k + 2*(r*r-1)*t = r*v := by omega
  have hv' : 1 ≤ v := by
    by_contra! hh
    rw [show v = 0 by omega,mul_zero] at hk
    omega
  have el : 1 + 2*r*t ≤ v := by
    have hh : v+r*r-1 = v+(r*r-1) := by omega
    rw [hh] at hl
    apply Nat.le_of_mul_le_mul_left _ hq
    have eq := congrArg (r * ·) ee
    nlinarith only [eq,hl,show r*r = (r*r-1)+1 by omega,
      congrArg (· * v) (show r*r = (r*r-1)+1 by omega)]
  split at hs
  next en =>
    let f := (r*k-v)/(r*r-1)
    have ef : r*k = v+(r*r-1)*(v-2*r*t) := by
      rw [Nat.mul_sub, ← Nat.add_sub_assoc (Nat.mul_le_mul_left _ (by omega : 2*r*t ≤ v))]
      have eq := congrArg (r * ·) ee
      have er : r*r = (r*r-1)+1 := by omega
      have ev := congrArg (· * v) er
      have h₀ : r*k + (r*r-1)*(2*r*t) = v+(r*r-1)*v := by nlinarith only [eq,ev]
      omega
    have fval : f = v-2*r*t := by
      unfold f
      rw [ef, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hq]
    have hmem : f ∈ pick ds v := List.mem_filter.mpr
      ⟨cov _ ((hf en).2.trans (en ▸ dvd_mul_left v r)),decide_eq_true (hf en).2⟩
    have answer : (v+(r*r-1)*f)/r = k := by rw [fval,← ef,Nat.mul_div_cancel_left _ hr.pos]
    have hp := List.all_eq_true.mp hs _ hmem
    dsimp only at hp
    rw [answer] at hp
    exact enter hp he
  next =>
    have ht' : t ≤ (v-1)/(2*r) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2*r)).mpr (by rw [mul_comm]; omega)
    have e := hrun hs ht'
    rwa [show r*v-2*(r*r-1)*t = k by omega] at e

inductive Rule where
  | unit
  | prime
  | product (p : ℕ)
  | action (p : ℕ)
  | abelian (p : ℕ)

structure Node where
  n : ℕ
  fs : List Factor
  rule : Rule
  floor : ℕ
  values : List ℕ

inductive Book where
  | leaf (x : Node)
  | join (pivot : ℕ) (left right : Book)

def Book.find : Book → ℕ → Option Node
  | .leaf x,n => if x.n = n then some x else none
  | .join d l r,n => if n < d then l.find n else r.find n

def Book.all (test : Node → Bool) : Book → Bool
  | .leaf x => test x
  | .join _ l r => l.all test && r.all test

def cert_counts (db : Book) (n : ℕ) :=
  match db.find n with
  | some x => x.values
  | none => List.range (n+1)

def prior (db : Book) (n d : ℕ) :=
  if d < n then cert_counts db d else List.range (d+1)

def pack : List ℕ → ℕ
  | [] => 0
  | x :: xs => (2^x) ||| pack xs

lemma unpack {xs : List ℕ} {k : ℕ} (h : (pack xs).testBit k = true) : k ∈ xs := by
  induction xs with
  | nil => simp [pack] at h
  | cons x xs ih =>
    by_cases e : x = k
    · exact List.mem_cons.mpr (.inl e.symm)
    rw [pack, Nat.testBit_or, Nat.testBit_two_pow_of_ne e, Bool.false_or] at h
    exact List.mem_cons_of_mem _ (ih h)

def applyRule (n target : ℕ) (fs : List Factor) (T : ℕ → List ℕ) (ok : ℕ → Bool) (runs : RunTest) :
    Rule → Bool
  | .unit => decide (n = 1) && ok 1
  | .prime => decide (1 < n) && fs.all fun x => scanPrime (divisors fs) T n x.p ok runs
  | .product p => fs.any fun x =>
    decide (x.p = p) && quiet n target p fs && untouched n target x fs &&
    (T x.q).all fun a => (T (n/x.q)).all fun b => ok (a*b)
  | .action p => fs.any fun x =>
    decide (x.p = p ∧ x.a ≤ 2) && quiet n target p fs &&
    scanAction (divisors fs) T p x.q (n/x.q) target fun z => ok (z.value p x.q)
  | .abelian p => fs.any fun x =>
    decide (x.p = p ∧ x.a ≤ 2 ∧ ¬ x.q ∣ target) && quiet n target p fs &&
    untouched n target x fs

lemma arrow_weaken {n k l r p} (hle : l ≤ k) (h : Arrow n k r p) : Arrow n l r p := by
  obtain ⟨hr,hd,hp,d,hd',ht,he,hb⟩ := h
  exact ⟨hr,hd,hp,d,hd',ht,he,le_trans (by gcongr) hb⟩

lemma applyRule_sound {n k target fs T ok runs rule} (laws : Laws R A)
    (hk : R n k) (hf : factored n fs = true) (hc : Contains R T)
    (ht : target ≤ k) (he : target = 0 ∨ target = k)
    (hrun : RunSound ok runs) (h : applyRule n target fs T ok runs rule = true) : ok k = true := by
  have out {p} (hq : quiet n target p fs = true) : NoOut n k p :=
    fun s hs => quiet_sound hf hq s (arrow_weaken ht hs)
  have inside {x} (hx : x ∈ fs) (hq : untouched n target x fs = true) : NoIn n k x.p :=
    fun r hr => untouched_sound hf hx hq r (arrow_weaken ht hr)
  cases rule with
  | unit =>
    obtain ⟨hn,ho⟩ := Bool.and_eq_true_iff.mp h
    have := of_decide_eq_true hn
    have := laws.size hk
    rwa [show k = 1 by omega]
  | prime =>
    obtain ⟨hn,hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨r,v,hr,hd,hv,hi⟩ := laws.prime hk (of_decide_eq_true hn)
    obtain ⟨x,hx,rfl⟩ := factor_mem hf hr hd
    exact prime_sound hc hrun (divisor_cover hf) hr hv hi (List.all_eq_true.mp hs x hx)
  | product p =>
    obtain ⟨x,hx,hs⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at hs
    obtain ⟨⟨⟨rfl,hq⟩,hi⟩,ho⟩ := hs
    obtain ⟨a,b,ha,hb,rfl,_⟩ := laws.direct hk (factor_real hf hx) (out hq) (inside hx hi)
    exact List.all_eq_true.mp (List.all_eq_true.mp ho _ (hc ha)) _ (hc hb)
  | action p =>
    obtain ⟨x,hx,hs⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at hs
    obtain ⟨⟨⟨rfl,ha⟩,hq⟩,ho⟩ := hs
    have hx' := factor_real hf hx
    obtain ⟨z,hz,rfl,_⟩ := laws.action hk hx' (out hq) ha
    exact action_sound laws hc (divisor_cover hf) (Nat.div_dvd_of_dvd hx'.dvd) hz ht ho
  | abelian p =>
    obtain ⟨x,hx,hs⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at hs
    obtain ⟨⟨⟨rfl,ha,hn⟩,hq⟩,hi⟩ := hs
    obtain ⟨a,b,_,_,e,ea⟩ := laws.direct hk (factor_real hf hx) (out hq) (inside hx hi)
    exfalso
    apply hn
    rcases he with h0|h0
    · rw [h0]; exact dvd_zero _
    exact ⟨b,by rw [h0,e,ea ha]⟩

def capCheck (x : Node) (k : ℕ) :=
  decide (k = x.n ∨ (0 < k ∧ k*x.floor^3 ≤ x.n*(x.floor^2+x.floor-1)))

def nodeOK (db : Book) (x : Node) :=
  factored x.n x.fs &&
  (x.fs.all fun y => decide (x.floor ≤ y.p)) &&
  applyRule x.n 0 x.fs (prior db x.n)
    (fun k => gate (capCheck x k) ((pack x.values).testBit k))
    (runCheck (pack x.values)) x.rule

lemma find_sound {test : Node → Bool} {db : Book} {n x}
    (ht : db.all test = true) (hx : db.find n = some x) : x.n = n ∧ test x = true := by
  induction db with
  | leaf y =>
    rw [Book.find] at hx
    split at hx
    next he => cases hx; exact ⟨he,ht⟩
    next => contradiction
  | join d l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
    rw [Book.find] at hx
    split at hx
    · exact il hl hx
    exact ir hr hx

theorem table_sound {db : Book} (laws : Laws R A) (checked : db.all (nodeOK db) = true) :
    Contains R (cert_counts db) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hk
    unfold cert_counts
    split
    next x hx =>
      obtain ⟨he,ho⟩ := find_sound checked hx
      subst n
      have hc : Contains R (prior db x.n) := by
        intro d v hv
        unfold prior
        split
        next hd => exact ih _ hd hv
        next => exact List.mem_range.mpr (Nat.lt_succ_of_le (laws.size hv).2)
      obtain ⟨hs,hh⟩ := Bool.and_eq_true_iff.mp ho
      obtain ⟨hf,hr⟩ := Bool.and_eq_true_iff.mp hs
      have hfloor : PrimeFloor x.floor x.n := by
        intro p hp hd
        obtain ⟨y,hy,rfl⟩ := factor_mem hf hp hd
        exact of_decide_eq_true (List.all_eq_true.mp hr y hy)
      have hu : gate (capCheck x k) ((pack x.values).testBit k) = true :=
        applyRule_sound laws hk hf hc (Nat.zero_le k) (.inl rfl)
          (runCheck_sound (pack x.values) (capCheck x)) hh
      apply unpack
      apply enter hu
      unfold capCheck
      apply decide_eq_true
      exact (laws.cap hk hfloor).imp_right fun h => ⟨(laws.size hk).1,h⟩
    next => exact List.mem_range.mpr (Nat.lt_succ_of_le (laws.size hk).2)

end Kourovka2052.Phase2
