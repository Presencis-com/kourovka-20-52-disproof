module

public import Kourovka2052.LinearActions

@[expose] public section

/-! One inclusion of bitsets checks an entire prime-index progression.
Only the shift recurrence is trusted in the proof of inclusion. -/

namespace Kourovka2052.Phase2

abbrev RunTest := ℕ → ℕ → ℕ → Bool

def RunSound (ok : ℕ → Bool) (check : RunTest) : Prop :=
  ∀ {peak step last t : ℕ}, check peak step last = true → t ≤ last → ok (peak-step*t) = true

def maskFor (step last : ℕ) : ℕ :=
  if last = 0 then 1 else (2^(step*(last+1))-1)/(2^step-1)

def runCheck (bits peak step last : ℕ) : Bool :=
  let mask := maskFor step last
  let slice := bits >>> (peak-step*last)
  decide (step*last ≤ peak ∧ mask = (2^(step*last) ||| (mask >>> step)) ∧
    (mask ||| slice) = slice)

lemma bit_down {mask step last t : ℕ}
    (he : mask = (2^(step*last) ||| (mask >>> step))) (ht : t ≤ last) :
    mask.testBit (step*(last-t)) = true := by
  induction t with
  | zero =>
    rw [Nat.sub_zero]
    have hh := congrArg (fun n : ℕ => n.testBit (step*last)) he
    rw [Nat.testBit_or,Nat.testBit_two_pow_self,Bool.true_or] at hh
    exact hh
  | succ t ih =>
    have hh := congrArg (fun n : ℕ => n.testBit (step*(last-(t+1)))) he
    have eq : step + step*(last-(t+1)) = step*(last-t) := by
      rw [add_comm,← Nat.mul_succ,show (last-(t+1)).succ = last-t by omega]
    rw [Nat.testBit_or,Nat.testBit_shiftRight,eq,ih (by omega),Bool.or_true] at hh
    exact hh

theorem runCheck_sound (bits : ℕ) (guard : ℕ → Bool) :
    RunSound (fun k => !guard k || bits.testBit k) (runCheck bits) := by
  intro peak step last t hc ht
  let mask := maskFor step last
  let slice := bits >>> (peak-step*last)
  obtain ⟨hle,he,hs⟩ := of_decide_eq_true hc
  have hb := bit_down he ht
  have hh := congrArg (fun n : ℕ => n.testBit (step*(last-t))) hs
  change (mask ||| slice).testBit (step*(last-t)) = slice.testBit (step*(last-t)) at hh
  rw [Nat.testBit_or,hb,Bool.true_or] at hh
  have eq : peak-step*last + step*(last-t) = peak-step*t := by
    have := Nat.mul_le_mul_left step ht
    rw [Nat.mul_sub]
    omega
  unfold slice at hh
  rw [Nat.testBit_shiftRight,eq] at hh
  dsimp only
  rw [← hh,Bool.or_true]

def noRuns : RunTest := fun _ _ _ => false

lemma noRuns_sound (ok : ℕ → Bool) : RunSound ok noRuns := by
  intro _ _ _ _ h _
  exact (Bool.false_ne_true h).elim

end Kourovka2052.Phase2
