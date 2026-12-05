import OMAStatements.S_mo_332926
import Mathlib

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

namespace OMA.P332926

variable {K : Type} [MeasurableSpace K] [MeasurableSingletonClass K]

/-- A measure carried by a finite set `S` is absolutely continuous with respect to any measure
charging every point of `S`. -/
lemma ac_of_finset (μ ρ : Measure K) (S : Finset K)
    (hμ : μ (↑S : Set K)ᶜ = 0) (hρ : ∀ x ∈ S, ρ {x} ≠ 0) : μ ≪ ρ := by
  refine Measure.AbsolutelyContinuous.mk fun A _ hA => ?_
  have hsub : A ⊆ (↑S : Set K)ᶜ := by
    intro a ha haS
    have hle : ρ {a} ≤ ρ A := measure_mono (Set.singleton_subset_iff.mpr ha)
    rw [hA] at hle
    exact hρ a haS (le_antisymm hle zero_le)
  exact measure_mono_null hsub hμ

/-- The Radon-Nikodym derivative at an atom of the reference measure. -/
lemma rnDeriv_singleton (μ ρ : Measure K) [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hac : μ ≪ ρ) (x : K) (hx : ρ {x} ≠ 0) :
    μ.rnDeriv ρ x = μ {x} / ρ {x} := by
  have h := Measure.setLIntegral_rnDeriv hac {x}
  rw [lintegral_singleton] at h
  rw [← h]
  exact (ENNReal.mul_div_cancel_right hx (measure_ne_top ρ {x})).symm

/-- Explicit formula for the Kullback-Leibler divergence of a finitely supported measure. -/
lemma klDiv_finset (μ ρ : Measure K) [IsFiniteMeasure μ] [IsFiniteMeasure ρ] (S : Finset K)
    (hμ : μ (↑S : Set K)ᶜ = 0) (hρ : ∀ x ∈ S, ρ {x} ≠ 0) :
    klDiv μ ρ = ENNReal.ofReal (∑ x ∈ S, μ.real {x} * Real.log (μ.real {x} / ρ.real {x})
      + ρ.real Set.univ - μ.real Set.univ) := by
  have hac := ac_of_finset μ ρ S hμ hρ
  have hae : ∀ᵐ x ∂μ, x ∈ (↑S : Set K) := by
    rw [ae_iff]
    exact hμ
  have hint : Integrable (llr μ ρ) μ := by
    have hon : IntegrableOn (llr μ ρ) (↑S : Set K) μ := IntegrableOn.finset
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hon
  rw [klDiv_of_ac_of_integrable hac hint, integral_eq_setIntegral hae,
    setIntegral_finset S IntegrableOn.finset]
  congr 3
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [smul_eq_mul, llr, rnDeriv_singleton μ ρ hac x (hρ x hx), ENNReal.toReal_div]
  rfl

end OMA.P332926

open OMA.P332926 in
theorem OMA.solution : type_of% @OMA.S_mo_332926.main := by
  intro K _ _ _ _ _ μ ν S hμ hS νs hlim
  have hν : ∀ x ∈ S, (ν : Measure K) {x} ≠ 0 := by
    intro x hx
    have hpos := (hS x hx).2
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    simpa using hpos.ne'
  have hconv : ∀ x ∈ S, Tendsto (fun n => (νs n : Measure K) {x}) atTop
      (𝓝 ((ν : Measure K) {x})) := by
    intro x hx
    refine ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim ?_
    have hclopen : IsClopen ({x} : Set K) := ⟨isClosed_singleton, (hS x hx).1⟩
    simp [hclopen.frontier_eq]
  have hev : ∀ᶠ n in atTop, ∀ x ∈ S, (νs n : Measure K) {x} ≠ 0 := by
    rw [eventually_all_finset]
    intro x hx
    exact (hconv x hx).eventually_ne (hν x hx)
  rw [klDiv_finset (μ : Measure K) (ν : Measure K) S hμ hν]
  refine Tendsto.congr' (f₁ := fun n => ENNReal.ofReal
    (∑ x ∈ S, (μ : Measure K).real {x} *
        Real.log ((μ : Measure K).real {x} / (νs n : Measure K).real {x})
      + (νs n : Measure K).real Set.univ - (μ : Measure K).real Set.univ)) ?_ ?_
  · filter_upwards [hev] with n hn
    exact (klDiv_finset (μ : Measure K) (νs n : Measure K) S hμ hn).symm
  · refine ENNReal.tendsto_ofReal ?_
    have h1 : ∀ n, (νs n : Measure K).real Set.univ = (ν : Measure K).real Set.univ := by
      intro n
      simp
    simp only [h1]
    refine Tendsto.sub (Tendsto.add ?_ tendsto_const_nhds) tendsto_const_nhds
    refine tendsto_finsetSum _ fun x hx => ?_
    have hreal : Tendsto (fun n => (νs n : Measure K).real {x}) atTop
        (𝓝 ((ν : Measure K).real {x})) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (hconv x hx)
    have hνr : (ν : Measure K).real {x} ≠ 0 := by
      intro h0
      rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with h | h
      · exact hν x hx h
      · exact measure_ne_top _ _ h
    by_cases hμx : (μ : Measure K).real {x} = 0
    · simp [hμx]
    · refine tendsto_const_nhds.mul ?_
      refine (Real.continuousAt_log (div_ne_zero hμx hνr)).tendsto.comp ?_
      exact tendsto_const_nhds.div hreal hνr
