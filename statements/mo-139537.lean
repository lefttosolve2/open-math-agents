import Mathlib

/-!
# Exact entry laws for a matrix exponential with one Gaussian coupling

Source: https://mathoverflow.net/questions/139537 (Winton).
Credit: @SimonkingCat

All off-diagonal entries use the *same* real Gaussian variable. The diagonal
of M is -k, and the evolution is exp(i t M), with the sign in the question.
We use variance v (put v = σ² if σ denotes the standard deviation).
Small couplings, sparsity, nearly coincident diagonal entries and large time
motivate the question but have no specified cutoffs. The formula is uniform
in the choice of data in the sense that it holds for every such choice,
with no claim of a uniform convergence rate. Time is a positive integer.

A distribution on the complex plane is specified by all its bounded
continuous real test integrals. The explicit answer below is a limit of
finite sums of deterministic matrix entries weighted by one-dimensional
Gaussian interval probabilities. It also identifies singularity with
respect to planar area and distinguishes constant entries from atomless
ones for positive variance. No approximation to an eigenvector is assumed.
-/

namespace OMA.S_mo_139537

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator BoundedContinuousFunction

noncomputable section

def generator {n : ℕ} (k : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℝ)
    (t : ℕ) (x : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => Complex.I * (t : ℂ) * (-(k i : ℂ))) +
    x • (Matrix.of fun i j => if i = j then (0 : ℂ)
      else Complex.I * (t : ℂ) * (c i j : ℂ))

def entry {n : ℕ} (k : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℝ)
    (t : ℕ) (p q : Fin n) (x : ℝ) : ℂ :=
  NormedSpace.exp (generator k c t x) p q

def grid (m : ℕ) : Finset ℤ :=
  Finset.Icc (-((m : ℤ) + 1)^2) (((m : ℤ) + 1)^2)

def node (m : ℕ) (j : ℤ) : ℝ := (j : ℝ) / ((m : ℝ) + 1)

def cell (m : ℕ) (j : ℤ) : Set ℝ := Ico (node m j) (node m (j + 1))

def rule (v : ℝ≥0) (f : ℝ → ℂ) (g : ℂ →ᵇ ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ grid m, (gaussianReal 0 v).real (cell m j) * g (f (node m j))

open scoped Classical
theorem main :
    ∀ (n : ℕ) (k : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℝ), c.IsSymm →
    ∀ (t : ℕ), 0 < t → ∀ (v : ℝ≥0) (p q : Fin n),
      let f := entry k c t p q
      let ν := (gaussianReal 0 v).map f
      (∀ (ρ : Measure ℂ), IsProbabilityMeasure ρ →
        (ρ = ν ↔ ∀ g : ℂ →ᵇ ℝ, Tendsto (rule v f g) atTop (𝓝 (∫ z, g z ∂ρ)))) ∧
      (volume (range f) = 0 ∧ ν (range f)ᶜ = 0) ∧
      (v ≠ 0 → ∀ z : ℂ, ν {z} = if ∀ x, f x = z then 1 else 0) := by
  sorry

end

end OMA.S_mo_139537
