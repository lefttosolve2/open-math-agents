import OMAStatements.S_mo_240379

open CategoryTheory OMA.S_mo_240379

theorem OMA.solution : type_of% @OMA.S_mo_240379.main := by
  intro R _ I J h n
  let f := (Ideal.Quotient.factorₐ R h).toLinearMap
  have hsur : Function.Surjective f := Ideal.Quotient.factor_surjective h
  have hS := LinearMap.shortExact_shortComplexKer hsur
  unfold idealQuotient
  rw [← Ideal.Quotient.factor_ker h]
  exact ⟨hS.hasProjectiveDimensionLT_X₁ (n+1),
    fun h₂ h₁ => hS.hasProjectiveDimensionLT_X₃ (n+1) h₁ h₂,
    hS.hasProjectiveDimensionLT_X₂ (n+1)⟩
