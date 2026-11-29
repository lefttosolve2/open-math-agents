import Mathlib

/-!
# Equivalent method for maximum likelihood estimation of covariance parameters

Source: https://mathoverflow.net/questions/151376
Credit: @jaredwilder

READING CHOICES:
- The question is whether the global optimizers of the displayed Gaussian log-likelihood
  and of the squared Frobenius covariance error coincide for all data and all dimensions.
- The model covariance is exactly (1-rho)*diag(tau_i^2) + rho*tau*tauᵀ + sigma^2*W*Wᵀ.
- The text's matrix dimensions for X are inconsistent with XXᵀ and the trace expression;
  we use X of shape n by m, the intended sample-by-column convention.
- The sample covariance S is XXᵀ/m with m positive.
- The log-likelihood is divided by its positive factor m and negated, hence is minimized:
  log det Omega + trace(Omega⁻¹*S); this is algebraically equivalent for m>0.
- Tau coordinates represent strictly positive standard deviations; sigma is nonnegative.
- Admissible parameters must give a positive definite covariance as required by Gaussian
  likelihood and the covariance interpretation. No restriction is imposed on rho besides this.
- A disproof needs one full-parameter-family dataset with a Frobenius optimizer that
  fails to maximize likelihood; comparing two arbitrary candidates alone is insufficient.
-/

namespace OMA.S_mo_151376

structure Params (n : ℕ) where
  tau : Fin n → ℝ
  rho : ℝ
  sigma : ℝ

def cov {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ) (p : Params n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if i = j then (1 - p.rho) * (p.tau i)^2 else 0) +
    p.rho * p.tau i * p.tau j +
    p.sigma^2 * ∑ l : Fin k, W i l * W j l

noncomputable def empirical {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (1 / (m : ℝ)) * ∑ l : Fin m, X i l * X j l

noncomputable def squaredError {n m k : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (p : Params n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (empirical X i j - cov W p i j)^2

noncomputable def likelihoodCost {n m k : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (p : Params n) : ℝ :=
  Real.log (Matrix.det (cov W p)) +
    ∑ i : Fin n, ∑ j : Fin n, (cov W p)⁻¹ i j * empirical X j i

def Admissible {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ) (p : Params n) : Prop :=
  (∀ i, 0 < p.tau i) ∧ 0 ≤ p.sigma ∧ Matrix.PosDef (cov W p)

def FrobeniusOptimal {n m k : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (p : Params n) : Prop :=
  Admissible W p ∧ ∀ q : Params n, Admissible W q →
    squaredError X W p ≤ squaredError X W q

def LikelihoodOptimal {n m k : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (p : Params n) : Prop :=
  Admissible W p ∧ ∀ q : Params n, Admissible W q →
    likelihoodCost X W p ≤ likelihoodCost X W q

/-- The asker's proposed equivalence, for arbitrary data in the full covariance family. -/
theorem main :
    ∀ (n m k : ℕ) (X : Matrix (Fin n) (Fin m) ℝ)
      (W : Matrix (Fin n) (Fin k) ℝ),
      0 < m → ∀ p : Params n,
        FrobeniusOptimal X W p ↔ LikelihoodOptimal X W p := by
  sorry

end OMA.S_mo_151376
