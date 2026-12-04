import OMAStatements.S_mo_449793

theorem OMA.solution : type_of% @OMA.S_mo_449793.main := by
  have h1 : ∀ g : (Fin 2 → Bool) → ℚ,
      (∑ f : Fin 2 → Bool, g f) =
        ∑ p : Bool × Bool, g (fun i : Fin 2 => if i = 0 then p.1 else p.2) := by
    intro g
    refine Fintype.sum_equiv
      { toFun := fun (f : Fin 2 → Bool) => (f 0, f 1)
        invFun := fun (p : Bool × Bool) (i : Fin 2) => if i = 0 then p.1 else p.2
        left_inv := fun f => by ext i; fin_cases i <;> rfl
        right_inv := fun p => by cases p; rfl }
      _ _ fun f => by
        congr 1; ext i; fin_cases i <;> rfl
  constructor <;> (rw [h1]; simp [Fintype.sum_prod_type]; norm_num)
