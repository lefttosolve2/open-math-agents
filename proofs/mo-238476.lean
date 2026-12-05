import OMAStatements.S_mo_238476

namespace OMA.P_mo_238476

open OMA.S_mo_238476

theorem solution : type_of% @OMA.S_mo_238476.main := by
  constructor
  · have hsub : incidence ⊆ {p : V × V × V | p.2.2 2 = 0} := by
      intro p ⟨h1, h2, hspan⟩
      let K : Submodule ℂ V := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2)
      have hle : Submodule.span ℂ ({p.1, p.2.1} : Set V) ≤ K := by
        rw [Submodule.span_le]
        rintro v (rfl | rfl)
        · exact h1
        · exact h2
      exact hle hspan
    have hclosed : IsClosed {p : V × V × V | p.2.2 2 = 0} :=
      isClosed_eq ((continuous_apply (2 : Fin 3)).comp (continuous_snd.comp continuous_snd)) continuous_const
    exact closure_minimal hsub hclosed
  · exact ⟨fun _ => 1, by simp⟩

end OMA.P_mo_238476

theorem OMA.solution : type_of% @OMA.S_mo_238476.main :=
  OMA.P_mo_238476.solution
