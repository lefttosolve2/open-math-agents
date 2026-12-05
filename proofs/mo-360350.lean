import OMAStatements.S_mo_360350

theorem OMA.solution : type_of% @OMA.S_mo_360350.main := by
  intro A _ k
  let f : A →ₗ[A] (Fin (k+1) → A) := LinearMap.pi (fun _ => LinearMap.id)
  let g : (Fin (k+1) → A) →ₗ[A] A := LinearMap.proj (0 : Fin (k+1))
  exact ⟨f, g, rfl⟩
