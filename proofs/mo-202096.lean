import OMAStatements.S_mo_202096

open OMA.S_mo_202096

theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    constructor
    · rw [Matrix.det_fin_three]
      cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;>
        simp [matrix, h0, h1, h2] <;> norm_num
    · intro i; simp [matrix]
  · intro s i j hij
    simp only [matrix, hij, ↓reduceIte]
    split_ifs <;> norm_num
  · intro i j hij
    have hsum : ∀ g : (Fin 3 → Bool) → ℚ,
        (∑ s : Fin 3 → Bool, g s) =
          ∑ p : Bool × Bool × Bool, g (fun k : Fin 3 =>
            match k.val with | 0 => p.1 | 1 => p.2.1 | _ => p.2.2) := by
      intro g
      refine Fintype.sum_equiv
        { toFun := fun (s : Fin 3 → Bool) => (s 0, s 1, s 2)
          invFun := fun p (k : Fin 3) => match k.val with | 0 => p.1 | 1 => p.2.1 | _ => p.2.2
          left_inv := fun s => by ext k; fin_cases k <;> rfl
          right_inv := fun ⟨a, b, c⟩ => rfl }
        _ _ fun s => by congr 1; ext k; fin_cases k <;> rfl
    rw [hsum]
    fin_cases i <;> fin_cases j <;> simp_all [matrix, Fintype.sum_prod_type] <;> norm_num
  · decide
