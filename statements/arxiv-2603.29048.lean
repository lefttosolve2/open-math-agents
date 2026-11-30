import Mathlib

/-!
# Geometric decay in the De Giorgi iteration

Maurizio Grasselli and Andrea Poiatti,
*Asymptotic stabilization of weak solutions to phase-field equations with non-degenerate
mobility and singular potential*, Lemma A.2.
https://arxiv.org/abs/2603.29048

A nonnegative sequence satisfying the superlinear recurrence (A.1) decays geometrically
when its initial value satisfies the explicit threshold (A.2). The statement includes
both the bound (A.3) and convergence to zero.
-/

namespace OMA.S_arxiv_2603_29048

open Filter Topology

theorem main :
    ∀ (y : ℕ → ℝ) (C b ε : ℝ) (hC : 0 < C) (hb : 1 < b) (hε : 0 < ε)
    (hy : ∀ n, 0 ≤ y n)
    (hrec : ∀ n : ℕ, y (n + 1) ≤ C * b ^ n * y n ^ (1 + ε))
    (hinit : y 0 ≤ C ^ (-(1 / ε)) * b ^ (-(1 / ε ^ (2 : ℕ)))),
    (∀ n : ℕ, y n ≤ (C ^ (-(1 / ε)) * b ^ (-(1 / ε ^ (2 : ℕ)))) *
      b ^ (-(n : ℝ) / ε)) ∧ Tendsto y atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2603_29048
