import OMAStatements.S_mo_404289
open MeasureTheory
 theorem OMA.solution : type_of% @OMA.S_mo_404289.main := by
  intro Ω ι m0 inst μ prob X ℱ hX hM
  let 𝒩 := Filtration.natural X hX
  have hA : StronglyAdapted 𝒩 X := Filtration.stronglyAdapted_natural hX
  have hle (i : ι) : 𝒩 i ≤ ℱ i := by
    change (⨆ j, ⨆ (_ : j ≤ i), MeasurableSpace.comap (X j) inferInstance) ≤ ℱ i
    refine iSup_le fun j => iSup_le fun hji => ?_
    exact le_trans (hM.1 j).measurable.comap_le (ℱ.mono hji)
  refine ⟨hA, ?_⟩
  intro i j hij
  calc
    μ[X j | 𝒩 i] =ᵐ[μ] μ[μ[X j | ℱ i] | 𝒩 i] :=
      (condExp_condExp_of_le (hle i) (ℱ.le i)).symm
    _ =ᵐ[μ] μ[X i | 𝒩 i] := condExp_congr_ae (hM.2 i j hij)
    _ =ᵐ[μ] X i := Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (𝒩.le i) (hA i) (hM.integrable i))
