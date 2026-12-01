import OMAStatements.S_mo_454906

namespace OMA.P_mo_454906

open MeasureTheory

theorem solution_main : ∀ (Ω : Type) [m : MeasurableSpace Ω] (𝓕 : Filtration NNReal m)
    (σ τ : Ω → WithTop NNReal) (hσ : IsStoppingTime 𝓕 σ), IsStoppingTime 𝓕 τ →
    MeasurableSet[hσ.measurableSpace] {ω | σ ω < τ ω} := by
  intro Ω m 𝓕 σ τ hσ hτ
  have h := hτ.measurableSet_stopping_time_le hσ
  have hset : {ω | σ ω < τ ω} = {ω | τ ω ≤ σ ω}ᶜ := by
    ext ω
    simp [not_le]
  rw [hset]
  exact h.compl

end OMA.P_mo_454906

theorem OMA.solution : type_of% @OMA.S_mo_454906.main := OMA.P_mo_454906.solution_main
