import Mathlib

/-!
# Quantitative Mautner phenomenon for SL₂ over the reals

MathOverflow question by user3293260, https://mathoverflow.net/questions/507766

The action of `SL(2, ℝ)` is continuous on a compact Hausdorff space with its Borel
σ-algebra. The weak-star distance is supplied by a pseudometric inducing the
Mathlib weak topology on probability measures. The minimal parabolic consists of
upper triangular matrices. Its unit ball uses entrywise maximum distance to the
identity. The corresponding unipotent unit ball is parametrized by `[-1, 1]`,
with normalized Haar measure given by half the restricted Lebesgue measure.

Almost invariance bounds the total variation of the signed difference of the
pushed-forward measure and the original measure. The expanding diagonal flow is
`diag(exp t, exp (-t))`. An orbit average is the pushforward of normalized
Lebesgue measure on `[0, T]` by that flow acting on the starting point. The two
averages are compared as probability measures, with positive averaging time.

The three functions may depend on the action and the weak-star pseudometric.
They work uniformly over almost invariant measures at each error level and have
the prescribed limits as the error tends to zero from within `(0, 1]`. Both large
sets are taken to be measurable so their masses express the probability bounds.
-/

namespace OMA.S_mo_507766

open Filter MeasureTheory
open scoped MatrixGroups Topology

universe u

private def unipotent (v : ℝ) : SL(2, ℝ) :=
  ⟨!![1, v; 0, 1], by simp [Matrix.det_fin_two]⟩

private noncomputable def diagonalFlow (t : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp t, 0; 0, Real.exp (-t)], by
    simp [Matrix.det_fin_two, ← Real.exp_add]⟩

private def parabolicUnitBall (p : SL(2, ℝ)) : Prop :=
  let M := (p : Matrix (Fin 2) (Fin 2) ℝ)
  M 1 0 = 0 ∧ ∀ i j : Fin 2, |(M - 1) i j| ≤ 1

private noncomputable def orbitAverage {X : Type u} [MeasurableSpace X]
    [MulAction SL(2, ℝ) X] (time : ℝ) (x : X) : Measure X :=
  Measure.map (fun t : ℝ => diagonalFlow t • x)
    ((ENNReal.ofReal (1 / time)) • volume.restrict (Set.Icc 0 time))

private def almostInvariant {X : Type u} [MeasurableSpace X] [MulAction SL(2, ℝ) X]
    (μ : ProbabilityMeasure X) (ε : ℝ) : Prop :=
  ∀ p : SL(2, ℝ), parabolicUnitBall p →
    let pushed := Measure.map (fun x : X => p • x) (μ : Measure X)
    ((pushed.toSignedMeasure - (μ : Measure X).toSignedMeasure).totalVariation Set.univ)
      ≤ ENNReal.ofReal ε

private def closeAverages {X : Type u} [MeasurableSpace X] [MulAction SL(2, ℝ) X]
    (d : PseudoMetricSpace (ProbabilityMeasure X)) (time error : ℝ) (x y : X) : Prop :=
  ∃ ν ν' : ProbabilityMeasure X,
    (ν : Measure X) = orbitAverage time x ∧
    (ν' : Measure X) = orbitAverage time y ∧
    @dist _ d.toDist ν ν' ≤ error

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X] [MulAction SL(2, ℝ) X]
      [ContinuousSMul SL(2, ℝ) X]
      (d : PseudoMetricSpace (ProbabilityMeasure X)),
      d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (ProbabilityMeasure X)) →
      ∃ (mass time error : ℝ → ℝ),
        Tendsto mass (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝 1) ∧
        Tendsto time (𝓝[Set.Ioc (0 : ℝ) 1] 0) atTop ∧
        Tendsto error (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝 0) ∧
        ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
          0 < mass ε ∧ mass ε ≤ 1 ∧ 0 < time ε ∧ 0 < error ε ∧
          ∀ μ : ProbabilityMeasure X, almostInvariant μ ε →
            ∃ A : Set X, MeasurableSet A ∧ ENNReal.ofReal (mass ε) ≤ (μ : Measure X) A ∧
              ∀ x ∈ A, ∃ V : Set ℝ, MeasurableSet V ∧ V ⊆ Set.Icc (-1) 1 ∧
                ENNReal.ofReal (2 * mass ε) ≤ volume V ∧
                ∀ v ∈ V, closeAverages d (time ε) (error ε) x (unipotent v • x) := by
  sorry

end OMA.S_mo_507766
