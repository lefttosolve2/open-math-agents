import Mathlib

/-!
# Mass conservation for fast diffusion on a closed manifold
https://mathoverflow.net/questions/221293

We specify Riemannian volume in charts by its density sqrt(det g). In those
same coordinates we use the divergence-form Laplace–Beltrami operator on the
smooth spatial test, so no classical derivatives of the solution are needed.
The separated time factor is the integral of q from s to S (zero at S).
-/
namespace OMA.S_mo_221293
open MeasureTheory Set
open scoped ContDiff Manifold ENNReal
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev I (n : ℕ) := 𝓘(ℝ, E n)
abbrev MetricField (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M] :=
  ∀ x : M, TangentSpace (I n) x →ₗ[ℝ] TangentSpace (I n) x →ₗ[ℝ] ℝ

noncomputable def coeff {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (g : MetricField n M) (e : OpenPartialHomeomorph M (E n)) (y : E n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => g (e.symm y) (mfderiv (I n) (I n) e.symm y (EuclideanSpace.single i 1))
    (mfderiv (I n) (I n) e.symm y (EuclideanSpace.single j 1))

noncomputable def jac {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (g : MetricField n M) (e : OpenPartialHomeomorph M (E n)) (y : E n) := Real.sqrt (coeff g e y).det

noncomputable def lap {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (g : MetricField n M) (ψ : M → ℝ) (x : M) : ℝ :=
  let e := chartAt (E n) x
  (∑ i : Fin n, fderiv ℝ (fun y => jac g e y * ∑ j : Fin n, (coeff g e y)⁻¹ i j *
    fderiv ℝ (fun z => ψ (e.symm z)) y (EuclideanSpace.single j 1)) (e x)
      (EuclideanSpace.single i 1)) / jac g e (e x)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (M : Type*) [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (E n) M] [IsManifold (I n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] (g : MetricField n M),
    (∀ x v w, g x v w = g x w v) → (∀ x v, v ≠ 0 → 0 < g x v v) →
    (∀ x : M, ∀ i j, ContDiffOn ℝ ∞ (fun y => coeff g (chartAt (E n) x) y i j) (chartAt (E n) x).target) →
    ∀ (μ : Measure M) [IsFiniteMeasure μ],
    (∀ (a : M) (s : Set M), MeasurableSet s → s ⊆ (chartAt (E n) a).source →
      μ s = ∫⁻ y in (chartAt (E n) a) '' s, ENNReal.ofReal (jac g (chartAt (E n) a) y)) →
    ∀ (m T : ℝ) (u : ℝ → M → ℝ) (u₀ : M → ℝ),
    0 < m → m < 1 → 0 < T → (∃ C : ℝ, ∀ x, |u₀ x| ≤ C) →
    Integrable u₀ μ → (∀ s ∈ Ico 0 T, Integrable (u s) μ) →
    ContinuousOn (fun s => ∫ x, u s x ∂μ) (Ico 0 T) →
    (∀ S ∈ Ioo 0 T, ∀ (ψ : M → ℝ), ContMDiff (I n) 𝓘(ℝ, ℝ) ∞ ψ →
      ∀ q : ℝ → ℝ, ContinuousOn q (Icc 0 S) →
        (∫ s in (0 : ℝ)..S, ((∫ x, u s x * ψ x ∂μ) * q s -
          (∫ x, (|u s x| ^ (m-1) * u s x) * lap g ψ x ∂μ) * (∫ r in s..S, q r))) =
        (∫ x, u₀ x * ψ x ∂μ) * (∫ r in (0 : ℝ)..S, q r)) →
    ∀ t ∈ Ico 0 T, (∫ x, u t x ∂μ) = ∫ x, u₀ x ∂μ := by
  sorry
end
end OMA.S_mo_221293
