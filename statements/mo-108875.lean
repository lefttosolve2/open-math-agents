import Mathlib

/-!
# A sharp upper bound on the correlated majority event

Source: https://mathoverflow.net/questions/108875
Credit: @jaredwilder

READING CHOICES:
- The question fixes an arbitrary natural k and any x between 0 and 2*k inclusive, with N=2*k+1 odd fair-coin flips in each majority vote.
- The first x coins are shared between two votes; the remaining N-x coins in each vote are independent, so each vote has an independent fair-binomial remainder.
- The event is that BOTH resulting total head counts are at most k. A coin flip is represented by its contribution 0 or 1 to the number of heads.
- The function fairCDF k m s is the probability that s previously observed heads plus m additional independent fair tosses has at most k heads. Its exact recursive definition averages over the two equally likely outcomes of each next coin.
- The function fairAvg x f is the expectation of f applied to the number of heads in x independent fair tosses. Its exact recursive definition averages the two outcomes of each fair coin.
- Thus quadMean k (N-x) x is the original joint probability, by conditioning on the x shared flips and squaring the conditional probability of each independent remainder.
- The proposed upper bound is exactly g(k,x)=1/4*(1+x/(2*k+1)) for all k>=0 and x<=2*k. There are no asymptotic or unstated large-k assumptions.
-/

namespace OMA.S_mo_108875

def fairAvg : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | j + 1, f => fairAvg j (fun s => (f s + f (s + 1)) / 2)

/-- Conditional probability that no more than `k` heads have been seen
when starting with `s` heads and flipping `m` more fair coins. -/
def fairCDF (k : ℕ) : ℕ → ℕ → ℚ
  | 0, s => if s ≤ k then 1 else 0
  | m + 1, s => (fairCDF k m s + fairCDF k m (s + 1)) / 2

def quadMean (k m x : ℕ) : ℚ :=
  fairAvg x (fun s => fairCDF k m s ^ 2)

/-- The correlated two-majority probability is bounded by the author's proposed
linear function of the number of shared coin flips, for every admissible k,x. -/
theorem main : ∀ (k x : ℕ), x ≤ 2*k →
    quadMean k (2*k+1-x) x ≤ (1/4 : ℚ)*(1 + (x : ℚ)/(2*k+1)) := by
  sorry

end OMA.S_mo_108875
