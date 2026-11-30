import Mathlib

/-!
# Sequential reweighting for the logistic Gaussian Bernoulli model

MathOverflow question 322505 and answer 337089.
https://mathoverflow.net/questions/322505

Propagate the previous observation-weighted state law through the Gaussian
logit transition, then weight by the likelihood of the incoming bit.
Normalizing gives the exact conditional probability at every positive-mass
history. The first observation instead weights the uniform initial law.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace OMA.S_mo_322505

noncomputable def transition : Kernel I I :=
  (Kernel.id ×ₖ Kernel.const I (gaussianReal 0 1)).map fun pe =>
    unitInterval.sigmoid (Real.log ((pe.1 : ℝ) / (1 - (pe.1 : ℝ))) + pe.2)

instance : IsMarkovKernel transition := by
  unfold transition
  exact Kernel.IsMarkovKernel.map _ (unitInterval.continuous_sigmoid.measurable.comp (by fun_prop))

noncomputable def emission : Kernel I Bool where
  toFun := bernoulliMeasure true false
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hp := unitInterval.toNNReal_continuous.measurable.coe_nnreal_ennreal
    simp_rw [bernoulliMeasure_apply _ hs]
    split_ifs
    · exact measurable_const
    · exact hp
    · exact hp.comp unitInterval.measurable_symm
    · exact measurable_const

instance : IsMarkovKernel emission where
  isProbabilityMeasure p := by
    change IsProbabilityMeasure (bernoulliMeasure true false p)
    infer_instance

noncomputable def step : Kernel I (I × Bool) :=
  transition ⊗ₖ emission.prodMkLeft I

instance : IsMarkovKernel step := by
  unfold step
  infer_instance

noncomputable def likelihood (b : Bool) (p : I) : ℝ≥0∞ :=
  emission p {b}

noncomputable def update (ν : Measure I) (b : Bool) : Measure I :=
  (transition ∘ₘ ν).withDensity (likelihood b)

theorem main :
    (∀ (b : Bool) (S : Set I), MeasurableSet S →
      ((volume : Measure I) ⊗ₘ emission) (S ×ˢ {b}) =
        (volume.withDensity (likelihood b)) S) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (p : Ω → I) (hp : Measurable p) (H : Set Ω) (b : Bool) (S : Set I),
      MeasurableSet H → MeasurableSet S →
      let joint := μ ⊗ₘ (step.comap p hp)
      let next := update ((μ.restrict H).map p) b
      joint (H ×ˢ (S ×ˢ {b})) = next S ∧
      joint (H ×ˢ (S ×ˢ {b})) / joint (H ×ˢ (univ ×ˢ {b})) = next S / next univ) := by
  sorry

end OMA.S_mo_322505
