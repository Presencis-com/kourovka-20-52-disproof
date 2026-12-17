module

public import Kourovka2052.Coverage

@[expose] public section

/-! The complete list of odd primes up to the size bound. -/

namespace Kourovka2052

def smallPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
   43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
   229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
   293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
   373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
   443, 449, 457, 461, 463, 467]

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem sortedPrimes : smallPrimes.Pairwise (· < ·) := by decide +kernel

theorem primeEntries : ∀ p ∈ smallPrimes, Nat.Prime p := by decide +kernel

theorem primeCover : ∀ p ∈ List.range 468, 3 ≤ p → Nat.Prime p → p ∈ smallPrimes := by
  decide +kernel

def block (lo hi : ℕ) := scan lo hi smallPrimes 1 [] [1]

theorem excludeBlock {lo hi n : ℕ} {b : ℕ → ℕ} (M : Model n b)
    (h : block lo hi = false) (hl : lo ≤ n) (hh : n < hi) : False := by
  have hs : block lo hi = true := by
    refine scan_ok M hl hh smallPrimes sortedPrimes primeEntries 1 n [] [1]
      (one_mul _).symm ?_ (fun _ hm => (List.not_mem_nil hm).elim) ?_
    · intro r hr hd
      obtain ⟨h3,h467⟩ := M.smooth hr hd
      exact ⟨primeCover r (List.mem_range.mpr (by omega)) h3 hr, hr.not_dvd_one⟩
    intro d hd
    rw [Nat.dvd_one.mp hd]
    exact List.mem_cons_self
  rw [h] at hs
  contradiction

end Kourovka2052
