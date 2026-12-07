import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# MathOverflow 309564: Cyclic vectors for regular representations

Let `K` be a compact real Lie group equipped with a left Haar measure `μ`, acting on `L^2(K, μ)`
by the left regular representation `(k · v)(x) = v(k⁻¹ x)`. Does there always exist a cyclic
vector `v ∈ L^2(K, μ)` (so that the complex linear span of `A = {k · v : k ∈ K}` is dense in
`L^2(K, μ)`) such that the indexed orbit `k ↦ k · v` (and hence the set `A = {k · v : k ∈ K}`) is
linearly independent over `ℂ`?

Source: https://mathoverflow.net/questions/309564
Author: geometricK
-/

namespace OMA.S_mo_309564

/-- The left regular representation `(k · v)(x) = v(k⁻¹ x)` of a group `K` on `L^2(K, μ)`. -/
noncomputable def leftRegular {K : Type*} [Group K] [MeasurableSpace K] [MeasurableMul K]
    (μ : MeasureTheory.Measure K) [μ.IsMulLeftInvariant] (k : K)
    (v : MeasureTheory.Lp ℂ 2 μ) : MeasureTheory.Lp ℂ 2 μ :=
  MeasureTheory.Lp.compMeasurePreserving (fun x : K => k⁻¹ * x)
    (MeasureTheory.measurePreserving_mul_left μ k⁻¹) v

/-- A vector `v ∈ L^2(K, μ)` is cyclic for the left regular representation if the complex linear
span of its orbit `{k · v : k ∈ K}` is dense in `L^2(K, μ)`. -/
def IsCyclicVector {K : Type*} [Group K] [MeasurableSpace K] [MeasurableMul K]
    (μ : MeasureTheory.Measure K) [μ.IsMulLeftInvariant]
    (v : MeasureTheory.Lp ℂ 2 μ) : Prop :=
  Dense ((Submodule.span ℂ (Set.range fun k : K => leftRegular μ k v) :
    Set (MeasureTheory.Lp ℂ 2 μ)))

/-- For every compact smooth real Lie group `K` equipped with a left Haar measure `μ`, `L^2(K, μ)`
admits a cyclic vector `v` for the left regular representation whose translates `{k · v : k ∈ K}`
are linearly independent over `ℂ`. -/
theorem main :
    ∀ (d : ℕ) (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) K]
      [LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) (↑(⊤ : ℕ∞)) K]
      [MeasurableSpace K] [BorelSpace K]
      (μ : MeasureTheory.Measure K) [μ.IsHaarMeasure],
      ∃ v : MeasureTheory.Lp ℂ 2 μ,
        IsCyclicVector μ v ∧
        LinearIndependent ℂ (fun k : K => leftRegular μ k v) := by
  sorry

end OMA.S_mo_309564
