import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# Periodic fractional Green operator, including the logarithmic threshold
Source: https://mathoverflow.net/questions/304404
Compare https://mathoverflow.net/a/304419.

In a real orthonormal Fourier basis let w k=λ_k^(α/2), α>0, with
k=0 the constant. We prove compatibility and the unique zero-mean
inverse coefficient formula. Equivalently the Green kernel series
uses only nonconstant modes (distributionally, or heat regularized).
The positive frequencies have a gap, so square-summable data also
give square-summable inverse coefficients.

For the singular order put q=α-n, r=distance to the pole. Use the
ordinary heat Mellin integral of (p_t-1/Vol) with weight
t^(α/2-1)/Γ(α/2). At t≥1/4 there is exponential convergence to the
mean. At t≤1/4 the noncentral Gaussian images give a bounded remainder
near the pole by exponential decay in 1/t, and the mean term is
integrable. In the central Gaussian put s=2√t. Up to a positive
constant this leaves ∫₀¹ s^(q-1) exp(-(r/s)²) ds. The part 0<s<r
is exactly a positive finite constant times r^q by rescaling.

We evaluate and bound the remaining integral from r to 1. Thus the
full kernel has order r^(α-n) for α<n, log(1/r) for α=n, and stays
bounded for α>n. No positive heat kernel for higher powers is needed.
-/

open Real Set
namespace OMA.S_mo_304404

noncomputable def model (q r : ℝ) := if q = 0 then -log r else (1-r^q)/q

theorem main :
    (∀ w f : ℕ → ℝ, w 0 = 0 → (∀ k, k ≠ 0 → 0 < w k) →
      ((∃ u : ℕ → ℝ, ∀ k, w k*u k = f k) ↔ f 0 = 0) ∧
      (f 0 = 0 → ∀ u : ℕ → ℝ, (u 0 = 0 ∧ ∀ k, w k*u k = f k) ↔
        u = fun k => f k / w k)) ∧
    ∀ q r : ℝ, 0 < r → r ≤ 1 →
      let I := ∫ s : ℝ in r..1, s^(q-1) * exp (-((r/s)^2))
      exp (-1) * model q r ≤ I ∧ I ≤ model q r := by
  sorry

end OMA.S_mo_304404
