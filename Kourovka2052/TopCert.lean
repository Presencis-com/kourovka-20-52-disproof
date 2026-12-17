module

public import Kourovka2052.ClassSieveCert

@[expose] public section

/-! Consecutive top orders. A survivor must justify every listed prime projection. -/

namespace Kourovka2052.Phase2

abbrev Goals := List (ℕ × List Record)
abbrev Manifest := ℕ → Option Goals

def projects (A : Trace) (n k : ℕ) (goals : Goals) : Prop :=
  ∀ g ∈ goals, ∃ z ∈ g.2, A n k g.1 z

def survives (manifest : Manifest) (A : Trace) (n : ℕ) : Prop :=
  ∃ goals, manifest n = some goals ∧ projects A n (n-262144) goals

def projectOK (T : ℕ → List ℕ) (n k : ℕ) (fs : List Factor) (g : ℕ × List Record) :=
  fs.any fun x => decide (x.p = g.1 ∧ x.a ≤ 2) && quiet n k x.p fs &&
    scanAction (divisors fs) T x.p x.q (n/x.q) k fun z =>
      gate (decide (z.value x.p x.q = k)) (decide (z ∈ g.2))

def topOK (db : Book) (manifest : Manifest) (n : ℕ) (fs : List Factor) (rule : Rule) :=
  let k := n-262144
  factored n fs &&
  match manifest n with
  | some gs => gs.all (projectOK (cert_counts db) n k fs)
  | none => applyRule n k fs (cert_counts db) (fun v => decide (v ≠ k)) noRuns rule

variable {R : Spectrum} {A : Trace} {db : Book} {manifest : Manifest}

lemma top_sound {n fs rule} (laws : Laws R A) (hc : Contains R (cert_counts db))
    (hk : R n (n-262144)) (h : topOK db manifest n fs rule = true) :
    survives manifest A n := by
  obtain ⟨hf,ht⟩ := Bool.and_eq_true_iff.mp h
  split at ht
  next gs he =>
    refine ⟨gs, he, ?_⟩
    intro g hg
    obtain ⟨x,hx,hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp ht g hg)
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at hs
    obtain ⟨⟨⟨hp,ha⟩,hq⟩,ho⟩ := hs
    have hx' := factor_real hf hx
    obtain ⟨z,hz,hv,hr⟩ := laws.action hk hx' (quiet_sound hf hq) ha
    have hh := action_sound laws hc (divisor_cover hf) (Nat.div_dvd_of_dvd hx'.dvd)
      hz hv.le ho
    exact ⟨z,of_decide_eq_true (enter hh (decide_eq_true hv.symm)),hp ▸ hr⟩
  next =>
    have hh := applyRule_sound laws hk hf hc le_rfl (.inr rfl) (noRuns_sound _) ht
    exact (of_decide_eq_true hh rfl).elim

def orderAt (i : ℕ) := 262149 + 6*i

abbrev Witness := List Factor × Rule

def batch (db : Book) (manifest : Manifest) (stop : ℕ) : ℕ → List Witness → Bool
  | start, [] => decide (start = stop)
  | start, x :: xs =>
    topOK db manifest (orderAt start) x.1 x.2 && batch db manifest stop (start+1) xs

def Interval (db : Book) (manifest : Manifest) (lo hi : ℕ) : Prop :=
  ∀ {R : Spectrum} {A : Trace}, Laws R A → Contains R (cert_counts db) →
    ∀ i, lo ≤ i → i < hi → R (orderAt i) (orderAt i-262144) → survives manifest A (orderAt i)

lemma batch_sound {lo hi xs} (h : batch db manifest hi lo xs = true) :
    Interval db manifest lo hi := by
  induction xs generalizing lo with
  | nil =>
    have he : lo = hi := of_decide_eq_true h
    intro R A laws hc i hl hu
    omega
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp h
    intro R A laws hc i hl hu hk
    rcases hl.eq_or_lt with rfl|hl
    · exact top_sound laws hc hk hx
    exact ih ht laws hc i hl hu hk

lemma Interval.join {lo mid hi} (l : Interval db manifest lo mid)
    (r : Interval db manifest mid hi) : Interval db manifest lo hi := by
  intro R A laws hc i hl hu hk
  rcases lt_or_ge i mid with h|h
  · exact l laws hc i hl h hk
  exact r laws hc i h hu hk

end Kourovka2052.Phase2
