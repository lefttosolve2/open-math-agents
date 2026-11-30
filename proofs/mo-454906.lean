import OMAStatements.S_mo_454906

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_454906.main := by
  intro Ω m 𝓕 σ τ hσ hτ
  have h := (IsStoppingTime.measurableSet_stopping_time_le hτ hσ).compl
  have e : {ω | τ ω ≤ σ ω}ᶜ = {ω | σ ω < τ ω} := by
    ext ω
    simp
  rw [e] at h
  exact h
