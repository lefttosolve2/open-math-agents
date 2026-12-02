import OMAStatements.S_mo_404289
import Mathlib

namespace OMA.S_mo_404289

open MeasureTheory

theorem w_main : type_of% @OMA.S_mo_404289.main := by
  intro Ω ι m0 _ μ _ X ℱ hX hM
  have hle : ∀ i, Filtration.natural X hX i ≤ ℱ i := fun i =>
    iSup₂_le fun j hji => (hM.1 j).measurable.comap_le.trans (ℱ.mono hji)
  refine ⟨Filtration.stronglyAdapted_natural hX, fun i j hij => ?_⟩
  have h1 : μ[μ[X j | ℱ i] | Filtration.natural X hX i] =ᵐ[μ]
      μ[X j | Filtration.natural X hX i] :=
    condExp_condExp_of_le (hle i) (ℱ.le i)
  have h2 : μ[μ[X j | ℱ i] | Filtration.natural X hX i] =ᵐ[μ]
      μ[X i | Filtration.natural X hX i] :=
    condExp_congr_ae (hM.condExp_ae_eq hij)
  have h3 : μ[X i | Filtration.natural X hX i] = X i :=
    condExp_of_stronglyMeasurable ((Filtration.natural X hX).le i)
      (Filtration.stronglyAdapted_natural hX i) (hM.integrable i)
  exact h1.symm.trans (h2.trans (Filter.EventuallyEq.of_eq h3))

end OMA.S_mo_404289

theorem OMA.solution : type_of% @OMA.S_mo_404289.main := OMA.S_mo_404289.w_main
