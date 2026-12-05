import Mathlib

-- Credit: @menelikbaye-digitalmethod

/-!
# Memory of uniformly random Dyck paths

Source: https://mathoverflow.net/questions/127029

A Dyck path of semilength n starts and ends at zero and stays nonnegative.
At a feasible prefix with r steps and u rises remaining, its current height
is r - 2u. Count all completions by their first step. A rise uses one of the
remaining rises, and a fall is available only at a positive height.
Counting only completions with a rise at offset j (zero is the next step)
and dividing by the total gives the uniform conditional probability.

After fixing any k initial steps, the probability of a rise at step
k+s+1 differs from its unconditional probability by at most k/(2(s+1)).
This also gives the bound for a fall by complementation, and implies
uniform asymptotic independence whenever k/t tends to zero.
-/

namespace OMA.S_mo_127029

def completions : ℕ → ℕ → ℕ
  | 0, u => if u = 0 then 1 else 0
  | r+1, u => (if 0 < u then completions r (u-1) else 0) +
      (if 2*u ≤ r then completions r u else 0)

def withRise : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r+1, u, 0 => if 0 < u then completions r (u-1) else 0
  | r+1, u, j+1 => (if 0 < u then withRise r (u-1) j else 0) +
      (if 2*u ≤ r then withRise r u j else 0)

def probability (r u j : ℕ) : ℚ := (withRise r u j : ℚ) / completions r u

theorem main : ∀ n k u s : ℕ, k+s < 2*n → n-k ≤ u → u ≤ n → 2*u ≤ 2*n-k →
    |probability (2*n-k) u s - probability (2*n) n (k+s)| ≤ (k:ℚ)/(2*(s+1)) := by
  sorry

end OMA.S_mo_127029
