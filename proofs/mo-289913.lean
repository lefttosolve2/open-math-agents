import OMAStatements.S_mo_289913

theorem OMA.solution : type_of% @OMA.S_mo_289913.main := by
  intro E _ _ _ I J K _ _ _ hIJ T ⟨_, hJ, hK⟩ ⟨hI, _, hK'⟩
  have m : ∀ A : E ≃ₗᵢ[ℝ] E, OMA.S_mo_289913.IsotropicOn A T → ∀ x ∈ T, A x ∈ Tᗮ :=
    fun A hA x hx => (Submodule.mem_orthogonal' _ _).2 (hA x hx)
  have hT : ∀ x ∈ T, x = 0 := fun x hx => by simpa [hIJ] using hI _ (m J hJ x hx) _ (m K hK x hx)
  have a : ∀ x, x ∈ Tᗮ := fun x => (Submodule.mem_orthogonal' _ _).2 fun u hu => by simp [hT u hu]
  have z : ∀ x : E, x = 0 := fun x => by simpa using hK' x (a x) (K x) (a _)
  exact ⟨fun x y => by rw [z x, z y]⟩
