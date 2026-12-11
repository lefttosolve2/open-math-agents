import OMAStatements.S_mo_495734
import Mathlib

/-!
The kernel is the regular conditional distribution `condDistrib (X t) (X s) μ`, which exists
because the state space is standard Borel. Mathlib's `condExp_ae_eq_integral_condDistrib` says
that the conditional expectation of `f (X t)` given `σ(X s)` is the integral of `f` against this
kernel evaluated at `X s`; the Markov property converts conditioning on `ℱ s` into this.
-/

theorem OMA.solution : type_of% @OMA.S_mo_495734.main := by
  intro Ω E mΩ _ _ _ μ _ ℱ X hX hM s t hst
  have hXs : Measurable (X s) := (hX s).mono (ℱ.le s) le_rfl
  have hXt : Measurable (X t) := (hX t).mono (ℱ.le t) le_rfl
  refine ⟨ProbabilityTheory.condDistrib (X t) (X s) μ, inferInstance, ?_⟩
  intro f hf hb
  obtain ⟨C, hC⟩ := hb
  have hint : MeasureTheory.Integrable (fun ω => f (X t ω)) μ :=
    MeasureTheory.Integrable.of_bound (hf.comp hXt).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => (Real.norm_eq_abs _).le.trans (hC _))
  exact (hM s t hst f hf ⟨C, hC⟩).trans
    (ProbabilityTheory.condExp_ae_eq_integral_condDistrib hXs hXt.aemeasurable
      hf.stronglyMeasurable hint)
