import OMAStatements.S_mo_405646

-- Refines @bigdegenenergy's proof (PR #257602).
open CategoryTheory MonoidalCategory BraidedCategory SymmetricCategory

theorem OMA.solution : type_of% @OMA.S_mo_405646.main := by
  intro C _ _ _ X D Y E _ _
  refine ⟨exactPairing_swap X D, exactPairing_swap Y E, ?_, rfl, ?_, rfl, ?_⟩
  · exact congrArg (η_ X D ≫ ·) (braiding_swap_eq_inv_braiding D X).symm
  · exact congrArg (η_ Y E ≫ ·) (braiding_swap_eq_inv_braiding E Y).symm
  · intro f g
    change _ ↔ _ ≫ (β_ X D).hom ≫ ε_ X D = _ ≫ (β_ Y E).hom ≫ ε_ Y E
    simp only [id_tensorHom, tensorHom_id]
    rw [braiding_naturality_right_assoc, braiding_naturality_left_assoc, cancel_epi]
