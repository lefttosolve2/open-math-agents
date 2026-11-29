import Mathlib

namespace OMA.S_arxiv_2510_19508

/-!
# Maximum purity of absolutely separable two-qubit states

arXiv:2510.19508, On the maximum purity of absolutely separable bipartite states,
Theorem 3.1 (the analytic two-qubit result of the abstract):

The maximum purity of absolutely separable two-qubit states is 3/8, and this maximum is
attained if and only if the eigenvalues are
lambda1 = lambda2 = 1/4 + 1/(4 sqrt 2) and lambda3 = lambda4 = 1/4 - 1/(4 sqrt 2).

Conventions, following Section 2 of the paper. Absolute separability of a state depends only on
its spectrum, and so does its purity tr(rho^2) = lambda1^2 + lambda2^2 + lambda3^2 + lambda4^2.
The paper uses the known spectral characterization, its criterion (2) with n = 2: a two-qubit
state whose eigenvalues in decreasing order are lambda1 ≥ lambda2 ≥ lambda3 ≥ lambda4 is
absolutely separable if and only if lambda1 ≤ lambda3 + 2 sqrt (lambda2 lambda4). The statement
below is therefore phrased on spectra: four nonnegative reals in decreasing order summing to 1.
-/

/-- The spectrum `l1 ≥ l2 ≥ l3 ≥ l4 ≥ 0`, `l1 + l2 + l3 + l4 = 1` of a two-qubit state. -/
def IsSpectrum (l1 l2 l3 l4 : ℝ) : Prop :=
  l2 ≤ l1 ∧ l3 ≤ l2 ∧ l4 ≤ l3 ∧ 0 ≤ l4 ∧ l1 + l2 + l3 + l4 = 1

/-- Criterion (2) of the paper: the spectrum of an absolutely separable two-qubit state. -/
def IsAbsSep (l1 l2 l3 l4 : ℝ) : Prop :=
  l1 ≤ l3 + 2 * Real.sqrt (l2 * l4)

/-- The purity `tr(rho^2)` in terms of the spectrum. -/
def purity (l1 l2 l3 l4 : ℝ) : ℝ := l1 ^ 2 + l2 ^ 2 + l3 ^ 2 + l4 ^ 2

/-- Theorem 3.1: absolutely separable two-qubit states have purity at most `3/8`, with equality
exactly for the spectrum `(1/4 + 1/(4√2), 1/4 + 1/(4√2), 1/4 - 1/(4√2), 1/4 - 1/(4√2))`, which is
itself the spectrum of an absolutely separable state. -/
theorem main :
    (∀ l1 l2 l3 l4 : ℝ, IsSpectrum l1 l2 l3 l4 → IsAbsSep l1 l2 l3 l4 →
      purity l1 l2 l3 l4 ≤ 3 / 8) ∧
    (∀ l1 l2 l3 l4 : ℝ, IsSpectrum l1 l2 l3 l4 → IsAbsSep l1 l2 l3 l4 →
      (purity l1 l2 l3 l4 = 3 / 8 ↔
        l1 = 1 / 4 + 1 / (4 * Real.sqrt 2) ∧ l2 = 1 / 4 + 1 / (4 * Real.sqrt 2) ∧
        l3 = 1 / 4 - 1 / (4 * Real.sqrt 2) ∧ l4 = 1 / 4 - 1 / (4 * Real.sqrt 2))) ∧
    (IsSpectrum (1 / 4 + 1 / (4 * Real.sqrt 2)) (1 / 4 + 1 / (4 * Real.sqrt 2))
        (1 / 4 - 1 / (4 * Real.sqrt 2)) (1 / 4 - 1 / (4 * Real.sqrt 2)) ∧
      IsAbsSep (1 / 4 + 1 / (4 * Real.sqrt 2)) (1 / 4 + 1 / (4 * Real.sqrt 2))
        (1 / 4 - 1 / (4 * Real.sqrt 2)) (1 / 4 - 1 / (4 * Real.sqrt 2))) := by
  sorry

end OMA.S_arxiv_2510_19508
