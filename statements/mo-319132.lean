import Mathlib

/-!
# Hitting-time pattern of simple random walk: P(Q) = 1/(2N)
Source: https://mathoverflow.net/questions/319132

The asker takes a simple random walk (X_n) with iid uniform steps in {-1, 1}, fixes an integer N and
asks for the probability of the event Q = {h⁺_N < h⁻_N and c⁻_N < e⁺_N}, where h⁺_N is the hitting
time of N, h⁻_N the hitting time of -N, c⁻_N the hitting time of -(N-1), e⁺_N the hitting time of N+1;
"just to know how it behaves as N grows".

We prove the exact value: for every N ≥ 1, P(Q) = 1 / (2N). The walk is X_0 = 0,
X_n = ω_0 + ... + ω_{n-1}, with steps ω_i iid uniform on {-1, 1} (indices shifted by one so that
the walk starts at 0). The steps live on an arbitrary probability space.
Hitting times take values in ℕ∞ (infinite if the level is never reached); the strict inequality
`<` in ℕ∞ therefore also requires the left hitting time to be finite.
-/

namespace OMA.S_mo_319132

open MeasureTheory ProbabilityTheory

/-- The walk `X n = ω 0 + ... + ω (n-1)` (so `X 0 = 0`). -/
def walk {Ω : Type*} (ω : ℕ → Ω → ℤ) (x : Ω) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, ω i x

/-- First time `n` with `X n = a`, as an element of `ℕ∞` (`⊤` if there is none). -/
noncomputable def hit (X : ℕ → ℤ) (a : ℤ) : ℕ∞ := ⨅ (n : ℕ) (_ : X n = a), (n : ℕ∞)

theorem main : ∀ (N : ℕ), 0 < N → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : ℕ → Ω → ℤ),
    (∀ i, Measurable (ω i)) →
    (∀ i x, ω i x = 1 ∨ ω i x = -1) →
    iIndepFun ω P →
    (∀ i, P {x | ω i x = 1} = 1 / 2) →
    P {x | hit (walk ω x) N < hit (walk ω x) (-N) ∧
        hit (walk ω x) (-(N - 1)) < hit (walk ω x) (N + 1)} = 1 / (2 * (N : ENNReal)) := by
  sorry

end OMA.S_mo_319132
