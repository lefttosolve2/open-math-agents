import Mathlib

/-!
# Exactness of SWKB quantization and classical orthogonal polynomials

Yuta Nasuda, https://arxiv.org/abs/2507.22381v2, §6, for the SWKB rule
(2.4) of the factorized Hamiltonian (2.1). The bound-state index is
specified by the Sturm oscillation characterization. The three
classical polynomial families in §3 are given by their differential
equations up to normalization. The wavefunctions may have analytic
prefactors and use analytic coordinates, including those in §3.
-/

open Set MeasureTheory Polynomial

namespace OMA.S_arxiv_2507_22381

/-- A square-integrable solution of the factorized Schrödinger equation. -/
def BoundState (I : Set ℝ) (W : ℝ → ℝ) (E : ℝ) (ψ : ℝ → ℝ) : Prop :=
  MemLp ψ 2 (volume.restrict I) ∧
  (∀ x ∈ I, DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ (deriv ψ) x) ∧
  (∀ x ∈ I, -deriv (deriv ψ) x + (W x ^ 2 - deriv W x) * ψ x = E * ψ x)

/-- The two turning points bound the classically allowed interval. -/
def ExactSWKB (I : Set ℝ) (W : ℝ → ℝ) (E : ℝ) (n : ℕ) : Prop :=
  ∃ a ∈ I, ∃ b ∈ I, a < b ∧
    (∀ x ∈ I, W x ^ 2 = E ↔ x = a ∨ x = b) ∧
    (∀ x ∈ Ioo a b, W x ^ 2 < E) ∧
    (∫ x in a..b, Real.sqrt (E - W x ^ 2)) = n * Real.pi

/-- Hermite, generalized Laguerre and Jacobi polynomial families. -/
inductive Family where
  | hermite
  | laguerre
  | jacobi

/-- Classical orthogonal polynomials, with an arbitrary nonzero normalization. -/
def ClassicalPolynomial (family : Family) (n : ℕ) (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ p.natDegree = n ∧
  match family with
  | .hermite => p.derivative.derivative - C 2 * X * p.derivative + C (2 * (n : ℝ)) * p = 0
  | .laguerre => ∃ α : ℝ, -1 < α ∧
      X * p.derivative.derivative + (C (α + 1) - X) * p.derivative + C (n : ℝ) * p = 0
  | .jacobi => ∃ α β : ℝ, -1 < α ∧ -1 < β ∧
      (1 - X ^ 2) * p.derivative.derivative +
        (C (β - α) - C (α + β + 2) * X) * p.derivative + C (n * (n + α + β + 1)) * p = 0

/-- A classical polynomial is the main factor of a wavefunction. -/
def ClassicalForm (I : Set ℝ) (family : Family) (n : ℕ) (ψ : ℝ → ℝ) : Prop :=
  ∃ (p : ℝ[X]) (weight coord : ℝ → ℝ), ClassicalPolynomial family n p ∧
    AnalyticOnNhd ℝ weight I ∧ AnalyticOnNhd ℝ coord I ∧
    (∀ x ∈ I, weight x ≠ 0 ∧ ψ x = weight x * p.eval (coord x))

/-- A positive-index level of the factorized Hamiltonian and its ground state. -/
def Level (I : Set ℝ) (W ψ₀ ψ : ℝ → ℝ) (E : ℝ) (n : ℕ) : Prop :=
  IsOpen I ∧ I.OrdConnected ∧ DifferentiableOn ℝ W I ∧ 0 < E ∧ 0 < n ∧
  (∀ x ∈ I, 0 < ψ₀ x ∧ deriv ψ₀ x = -W x * ψ₀ x) ∧
  BoundState I W 0 ψ₀ ∧ BoundState I W E ψ ∧
  {x ∈ I | ψ x = 0}.Finite ∧ {x ∈ I | ψ x = 0}.ncard = n

theorem main : ∀ (I : Set ℝ) (W ψ₀ ψ : ℝ → ℝ) (E : ℝ) (n : ℕ),
    Level I W ψ₀ ψ E n →
    (ExactSWKB I W E n ↔ ∃ (family : Family) (k₀ k : ℕ), k₀ ≠ k ∧
      ClassicalForm I family k₀ ψ₀ ∧ ClassicalForm I family k ψ) := by sorry

end OMA.S_arxiv_2507_22381
