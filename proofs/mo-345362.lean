import OMAStatements.S_mo_345362
import Mathlib

-- Credit: @Oceanswave
/-! Direct proof of `mo-345362`: push forward the canonical Lebesgue probability measure on the unit
interval `I` along the continuous injection `ι : I → C(E, E)` sending `t` to the constant function
`x ↦ (t, …, t)`. Since `ι` is injective and `volume` on `I` is a `NullSingletonClass` probability
measure, `μ = volume.map ι` is a non-atomic probability measure on `C(E, E)`, and precomposition by
any continuous `g` fixes `ι` pointwise and hence leaves `μ` invariant. -/

open MeasureTheory
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_345362.main := by
  intro d hd
  dsimp only
  let E := Fin d → ℝ
  let : MeasurableSpace C(E, E) := borel C(E, E)
  let : BorelSpace C(E, E) := ⟨rfl⟩
  let ι : I → C(E, E) := fun t => ContinuousMap.const E (fun _ : Fin d => (t : ℝ))
  have hι_cont : Continuous ι :=
    ContinuousMap.continuous_of_continuous_uncurry ι
      (continuous_pi fun _ => continuous_subtype_val.comp continuous_fst)
  have hι_meas : Measurable ι := hι_cont.measurable
  have hι_inj : Function.Injective ι := fun t₁ t₂ h => by
    apply Subtype.ext
    exact congr_fun (congr_arg (fun f : C(E, E) => f 0) h) ⟨0, hd⟩
  let μ : Measure C(E, E) := (volume : Measure I).map ι
  refine ⟨μ, Measure.isProbabilityMeasure_map hι_meas.aemeasurable, ⟨fun f => ?_⟩, fun g => ?_⟩
  · dsimp only [μ]
    rw [Measure.map_apply hι_meas (measurableSet_singleton f)]
    have hsub : (ι ⁻¹' {f}).Subsingleton := fun t₁ ht₁ t₂ ht₂ =>
      hι_inj (ht₁.trans ht₂.symm)
    exact hsub.measure_zero volume
  · dsimp only [μ]
    have hg_meas : Measurable (fun f : C(E, E) => f.comp g) :=
      (ContinuousMap.continuous_precomp g).measurable
    rw [Measure.map_map hg_meas hι_meas]
    have hcomp : (fun f : C(E, E) => f.comp g) ∘ ι = ι := by
      ext t x i
      rfl
    rw [hcomp]
