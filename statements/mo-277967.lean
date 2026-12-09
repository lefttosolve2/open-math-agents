import Mathlib

/-!
# Delaying the first zero of a trigonometric series
Source: https://mathoverflow.net/questions/277967

The post asks for the scale of the largest first positive zero among normalized
sums with `n` terms. We give two-sided growth estimates. For each `k`, a delay
beyond `2^k` is possible whenever `n ≥ 131072(k+1)^3+1`. For every normalized
sum with `n` terms the first positive zero exists and is at most
`4n ⋅ 2^(64n)`. These estimates give a stretched-exponential lower bound
and an exponential upper bound. In particular, the explicit power-upper-bound
question has a negative answer. The page has no posted answer.

The natural parameter `m` means `n = m+1`, with term zero equal to `sin(t)`.
Admissibility records exactly the coefficient, frequency, and normalization
conditions. Positivity before a certified zero identifies the first positive zero.
-/

namespace OMA.S_mo_277967

noncomputable def sineSum {n : ℕ} (a w : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * Real.sin (w i * t)

def Admissible {m : ℕ} (a w : Fin (m+1) → ℝ) : Prop :=
  (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ (∀ i, 0 < w i) ∧ a 0 = 1 ∧ w 0 = 1

def FirstPositiveZero {n : ℕ} (a w : Fin n → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ sineSum a w T = 0 ∧ ∀ t : ℝ, 0 < t → t < T → 0 < sineSum a w t

theorem main :
    (∀ k m : ℕ, 131072*(k+1)^3 ≤ m →
      ∃ a w : Fin (m+1) → ℝ, Admissible a w ∧
        ∃ T : ℝ, (2 : ℝ)^k < T ∧ FirstPositiveZero a w T) ∧
    (∀ (m : ℕ) (a w : Fin (m+1) → ℝ), Admissible a w →
      ∃ T : ℝ, T ≤ 4*((m : ℝ)+1) * 2^(64*(m+1)) ∧ FirstPositiveZero a w T) ∧
    (∀ C : ℝ, 0 < C → ∀ d N : ℕ, ∃ m : ℕ, N ≤ m+1 ∧
      ∃ a w : Fin (m+1) → ℝ, Admissible a w ∧
        ∃ T : ℝ, C*((m : ℝ)+1)^d < T ∧ FirstPositiveZero a w T) := by
  sorry

end OMA.S_mo_277967
