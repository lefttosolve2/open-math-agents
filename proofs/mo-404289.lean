import OMAStatements.S_mo_404289
import Mathlib

/-! The process is adapted to `ℱ`, so its natural filtration `𝒢` satisfies `𝒢 i ≤ ℱ i`.
For `i ≤ j` the tower property gives `E[X j | 𝒢 i] = E[E[X j | ℱ i] | 𝒢 i] = E[X i | 𝒢 i]`,
and `E[X i | 𝒢 i] = X i` because `X i` is `𝒢 i`-measurable and integrable (it agrees a.e.
with the conditional expectation `E[X i | ℱ i]`). -/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_404289.main := by
  intro Ω ι m0 _ μ _ X ℱ hX hmart
  obtain ⟨hadapt, hm⟩ := hmart
  have hle : ∀ i, Filtration.natural X hX i ≤ ℱ i := by
    intro i
    refine iSup₂_le fun j hj => ?_
    exact (((hadapt j).mono (ℱ.mono hj)).measurable).comap_le
  refine ⟨Filtration.stronglyAdapted_natural hX, fun i j hij => ?_⟩
  have hint : Integrable (X i) μ := integrable_condExp.congr (hm i i le_rfl)
  calc μ[X j | Filtration.natural X hX i]
      =ᵐ[μ] μ[μ[X j | ℱ i] | Filtration.natural X hX i] :=
        (condExp_condExp_of_le (hle i) (ℱ.le i)).symm
    _ =ᵐ[μ] μ[X i | Filtration.natural X hX i] := condExp_congr_ae (hm i j hij)
    _ = X i := condExp_of_stronglyMeasurable ((Filtration.natural X hX).le i)
        (Filtration.stronglyAdapted_natural hX i) hint
