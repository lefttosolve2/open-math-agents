import OMAStatements.S_mo_360516

theorem OMA.solution : type_of% @OMA.S_mo_360516.main := by
  intro F _ _ n A B
  have key : ∀ (M : Matrix (Fin n) (Fin n) F) (v : Fin n → F),
      v ∈ Module.End.eigenspace (Matrix.toLin' M) 1 ↔ M.mulVec v = v := by
    intro M v
    rw [Module.End.mem_eigenspace_iff]
    simp [Matrix.toLin'_apply]
  let E : {C : Matrix (Fin n) (Fin n) F // A * B * C = C} ≃
      (Fin n → Module.End.eigenspace (Matrix.toLin' (A * B)) 1) :=
    { toFun := fun C j => ⟨fun i => C.1 i j, by
        rw [key]
        funext i
        have := congrFun (congrFun C.2 i) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this⟩
      invFun := fun v => ⟨Matrix.of fun i j => (v j).1 i, by
        funext i j
        have := (key (A * B) (v j).1).mp (v j).2
        have := congrFun this i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this⟩
      left_inv := fun C => by
        apply Subtype.ext
        rfl
      right_inv := fun v => by
        funext j
        apply Subtype.ext
        rfl }
  rw [Nat.card_congr E, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Module.natCard_eq_pow_finrank (K := F), ← pow_mul, mul_comm]
