import OMAStatements.S_mo_155506

open OMA.S_mo_155506 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155506.main) := by
  intro h
  have e0 : ∀ f g : Equiv.Perm ℤ, f 0 ≠ g 0 → f ≠ g := fun f g hfg hfg' => hfg (by rw [hfg'])
  have hy2s : y₂ ≠ s₁ := e0 _ _ (by simp [y₂, s₁])
  have h1 : y₁ * y₂ ≠ y₁ * s₁ := fun h' => hy2s (mul_left_cancel h')
  have h2 : y₂ * y₁ ≠ y₁ * s₁ := e0 _ _ (by simp [y₁, y₂, s₁, Equiv.Perm.mul_apply])
  have h3 : s₁ * y₁ ≠ y₁ * s₁ := e0 _ _ (by simp [y₁, s₁, Equiv.Perm.mul_apply])
  have hg := congrArg (fun f : MonoidAlgebra ℚ (Equiv.Perm ℤ) => f.coeff (y₁ * s₁)) h
  simp only [x₁, x₂, mul_add, add_mul, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
    one_mul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_eq_of_ne' h1, Finsupp.single_eq_of_ne' h2, Finsupp.single_eq_of_ne' h3,
    Finsupp.single_eq_same, zero_add, add_zero] at hg
  exact one_ne_zero hg
