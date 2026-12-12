import Mathlib

/-!
# Weighted squared singular values of a long Gaussian matrix product

Source: https://mathoverflow.net/questions/451732

The matrices are real and their entries are independent standard Gaussians.
The norm of the product is its Euclidean operator norm. We use the eigenvalues
of its Gram matrix, with multiplicity, for the squared singular values.
The zero product is assigned all zero normalized eigenvalues. This event has
probability zero for the positive dimensions and factor counts used here.

For a fixed factor count, the dimension limit is interpreted as weak
convergence in probability of the empirical squared-singular-value measure.
It is tested by bounded continuous functions. The resulting density f is
represented by its continuous version on (0, 1) and set to zero outside
that interval. Both sequences use one-based sizes, so the index n represents
n + 1 factors and the index d represents dimension d + 1.

The post asks for the large-factor asymptotic of g(x) = x f(x). We state its
first-order profile, namely that the factor count times g at a fixed x
converges to θ / π, with x = (sin θ / θ) exp(θ cot θ − 1) and 0 < θ < π.
This also gives the zero unscaled limit while retaining the shape of the
weighted density. The profile comes from taking the large-factor limit in
Ipsen's Fuss–Catalan density parametrization (3.61), with the upper spectral
edge scaled to one as in the post.
https://arxiv.org/abs/1510.06128
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace OMA.S_mo_451732

abbrev MatrixSample (n d : ℕ) := Fin n × Fin d × Fin d → ℝ

noncomputable def gaussianLaw (n d : ℕ) : Measure (MatrixSample n d) :=
  Measure.pi fun _ : Fin n × Fin d × Fin d => gaussianReal 0 1

noncomputable def matrixProduct {n d : ℕ} (A : MatrixSample n d) :
    Matrix (Fin d) (Fin d) ℝ :=
  (List.ofFn fun k : Fin n => Matrix.of fun i j => A (k, i, j)).prod

noncomputable def spectralAverage {n d : ℕ} (φ : BoundedContinuousFunction ℝ ℝ)
    (A : MatrixSample n (d + 1)) : ℝ :=
  let P := matrixProduct A
  let normSq := ‖Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℝ) P‖ ^ 2
  let eigenvalues := (Matrix.isHermitian_conjTranspose_mul_self P).eigenvalues
  (∑ i : Fin (d + 1), φ (if normSq = 0 then 0 else eigenvalues i / normSq)) /
    ((d : ℝ) + 1)

noncomputable def profileLocation (θ : ℝ) : ℝ :=
  (Real.sin θ / θ) * Real.exp (θ * Real.cos θ / Real.sin θ - 1)

theorem main :
    ∃ f : ℕ → ℝ → ℝ,
      (∀ n, Integrable (f n) ∧ (∫ x, f n x) = 1 ∧
        (∀ x, 0 ≤ f n x) ∧
        (∀ x ∉ Set.Ioo (0 : ℝ) 1, f n x = 0) ∧
        ContinuousOn (f n) (Set.Ioo 0 1)) ∧
      (∀ (n : ℕ) (φ : BoundedContinuousFunction ℝ ℝ),
        (∀ d, Measurable (spectralAverage (n := n + 1) (d := d) φ)) ∧
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun d : ℕ => gaussianLaw (n + 1) (d + 1)
            {A | ε ≤ |spectralAverage φ A - (∫ x, φ x * f n x)|}) atTop (𝓝 0)) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
        x = profileLocation θ ∧
        Tendsto (fun n : ℕ => ((n : ℝ) + 1) * x * f n x) atTop (𝓝 (θ / Real.pi)) := by
  sorry

end OMA.S_mo_451732
