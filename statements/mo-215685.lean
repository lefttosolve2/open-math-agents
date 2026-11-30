import Mathlib

/-!
# Distributional recovery from mollification in Lebesgue spaces below exponent one

Thomas, MathOverflow question 215685, with an answer by Jean Duchon.
https://mathoverflow.net/questions/215685/hardy-space-lebesgue-space-for-p1

The proposed implication is that the common Lebesgue limit of the mollifications
recovers the original distribution whenever that limit is locally integrable.
Convergence uses the integral of the absolute difference to the power p,
which is equivalent to convergence in the usual Lᵖ quasi-norm for p > 0.
-/

namespace OMA.S_mo_215685

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def mollifierAt (φ : 𝓓((⊤ : Opens E), ℝ)) (t : ℝ) (ht : 0 < t) (x : E) :
    𝓓((⊤ : Opens E), ℝ) where
  toFun y := (t ^ Module.finrank ℝ E)⁻¹ * φ (t⁻¹ • (x - y))
  contDiff' := by
    apply contDiff_const.mul
    exact φ.contDiff.comp (f := fun y : E => t⁻¹ • (x - y)) (by fun_prop)
  hasCompactSupport' :=
    ((φ.hasCompactSupport.comp_smul (inv_ne_zero ht.ne')).comp_homeomorph
      (Homeomorph.subLeft x)).mul_left
  tsupport_subset' := subset_univ _

noncomputable def mollify (ρ : 𝓓'((⊤ : Opens E), ℝ)) (φ : 𝓓((⊤ : Opens E), ℝ))
    (t : ℝ) (x : E) : ℝ :=
  if ht : 0 < t then ρ (mollifierAt φ t ht x) else 0

end

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
      (p : ℝ), 0 < p → p < 1 →
      ∀ (ρ : 𝓓'((⊤ : Opens E), ℝ)) (f : E → ℝ),
        MemLp f (ENNReal.ofReal p) volume →
        (∀ (φ : 𝓓((⊤ : Opens E), ℝ)) (t : ℝ), 0 < t →
          MemLp (mollify ρ φ t) (ENNReal.ofReal p) volume) →
        (∀ φ : 𝓓((⊤ : Opens E), ℝ), (∫ x, φ x) = 1 →
          Tendsto (fun t => ∫ x, |mollify ρ φ t x - f x| ^ p) (𝓝[>] 0) (𝓝 0)) →
        LocallyIntegrable f volume →
        ∀ ψ : 𝓓((⊤ : Opens E), ℝ), ρ ψ = ∫ x, f x * ψ x := by
  sorry

end OMA.S_mo_215685
