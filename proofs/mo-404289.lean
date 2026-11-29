import OMAStatements.S_mo_404289
import Mathlib

open OMA.S_mo_404289

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_404289.main := by
  intro Ω ι m0 _ μ _ X ℱ hX hmart
  have hle : ∀ i, (Filtration.natural X hX) i ≤ ℱ i := by
    intro i
    show (⨆ j ≤ i, MeasurableSpace.comap (X j) _) ≤ ℱ i
    refine iSup₂_le fun j hj => ?_
    exact ((hmart.stronglyMeasurable j).measurable.comap_le).trans (ℱ.mono hj)
  refine ⟨Filtration.stronglyAdapted_natural hX, fun i j hij => ?_⟩
  have h1 : μ[μ[X j | ℱ i] | (Filtration.natural X hX) i] =ᵐ[μ]
      μ[X j | (Filtration.natural X hX) i] := condExp_condExp_of_le (hle i) (ℱ.le i)
  have h2 : μ[μ[X j | ℱ i] | (Filtration.natural X hX) i] =ᵐ[μ]
      μ[X i | (Filtration.natural X hX) i] := condExp_congr_ae (hmart.condExp_ae_eq hij)
  have h3 : μ[X i | (Filtration.natural X hX) i] = X i :=
    condExp_of_stronglyMeasurable ((Filtration.natural X hX).le i)
      (Filtration.stronglyAdapted_natural hX i) (hmart.integrable i)
  calc μ[X j | (Filtration.natural X hX) i]
        =ᵐ[μ] μ[μ[X j | ℱ i] | (Filtration.natural X hX) i] := h1.symm
    _ =ᵐ[μ] μ[X i | (Filtration.natural X hX) i] := h2
    _ = X i := h3
