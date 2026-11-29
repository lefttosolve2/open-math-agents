import OMAStatements.S_mo_68190
import Mathlib

/-!
# MO 68190 — conditional expectation interpretation

AI-assisted (Claude). Credit: @timlantin.
Source: https://mathoverflow.net/questions/68190

Both sides equal `∫ μ[1_E|m] * μ[1_A|m]`: take the conditional expectation inside the
integral and pull out the `m`-measurable factor.
-/

open MeasureTheory

namespace OMA.P68190

universe u

theorem key {Ω : Type u} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    (f g : Ω → ℝ) (hf : Integrable f μ) (hg : StronglyMeasurable[m] g)
    (hfg : Integrable (f * g) μ) :
    (∫ x, f x * g x ∂μ) = ∫ x, (μ[f | m]) x * g x ∂μ := by
  have h1 : (∫ x, (μ[f * g | m]) x ∂μ) = ∫ x, (f * g) x ∂μ := integral_condExp hm
  have h2 : μ[f * g | m] =ᵐ[μ] μ[f | m] * g :=
    condExp_mul_of_stronglyMeasurable_right hg hfg hf
  have h3 : (∫ x, (μ[f * g | m]) x ∂μ) = ∫ x, (μ[f | m] * g) x ∂μ := integral_congr_ae h2
  calc (∫ x, f x * g x ∂μ) = ∫ x, (f * g) x ∂μ := rfl
    _ = ∫ x, (μ[f * g | m]) x ∂μ := h1.symm
    _ = ∫ x, (μ[f | m] * g) x ∂μ := h3
    _ = ∫ x, (μ[f | m]) x * g x ∂μ := rfl

theorem ind_mul {Ω : Type u} (E : Set Ω) (g : Ω → ℝ) :
    (E.indicator (fun _ => (1:ℝ))) * g = E.indicator g := by
  funext x
  by_cases h : x ∈ E <;> simp [Set.indicator, h]

theorem half {Ω : Type u} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    (A E : Set Ω) (hE : MeasurableSet[m₀] E) :
    (∫ x, E.indicator (fun _ => (1:ℝ)) x * (μ[A.indicator (fun _ => (1:ℝ)) | m]) x ∂μ) =
      ∫ x, (μ[E.indicator (fun _ => (1:ℝ)) | m]) x * (μ[A.indicator (fun _ => (1:ℝ)) | m]) x ∂μ := by
  apply key m μ hm
  · exact (integrable_const (1:ℝ)).indicator hE
  · exact stronglyMeasurable_condExp
  · rw [ind_mul]
    exact integrable_condExp.indicator hE

theorem full {Ω : Type u} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    (A E : Set Ω) (hA : MeasurableSet[m₀] A) (hE : MeasurableSet[m₀] E) :
    ((∫ x, E.indicator (fun _ => (1:ℝ)) x * (μ[A.indicator (fun _ => (1:ℝ)) | m]) x ∂μ) =
      ∫ x, (μ[E.indicator (fun _ => (1:ℝ)) | m]) x * (μ[A.indicator (fun _ => (1:ℝ)) | m]) x ∂μ) ∧
    ((∫ x, E.indicator (fun _ => (1:ℝ)) x * (μ[A.indicator (fun _ => (1:ℝ)) | m]) x ∂μ) =
      ∫ x, A.indicator (fun _ => (1:ℝ)) x * (μ[E.indicator (fun _ => (1:ℝ)) | m]) x ∂μ) := by
  have h1 := half m μ hm A E hE
  have h2 := half m μ hm E A hA
  refine ⟨h1, ?_⟩
  refine Eq.trans h1 (Eq.trans ?_ h2.symm)
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

end OMA.P68190

theorem OMA.solution : type_of% @OMA.S_mo_68190.main :=
  fun Ω m₀ μ _ m hm A E hA hE => @OMA.P68190.full Ω m m₀ μ _ hm A E hA hE
