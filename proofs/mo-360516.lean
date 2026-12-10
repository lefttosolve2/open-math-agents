import OMAStatements.S_mo_360516

theorem OMA.aux_mo_360516 (F : Type) [Field F] [Finite F] (n : ℕ)
    (X : Matrix (Fin n) (Fin n) F) :
    Nat.card {C : Matrix (Fin n) (Fin n) F // X * C = C} =
      Nat.card F ^ (n * Module.finrank F (Module.End.eigenspace (Matrix.toLin' X) 1)) := by
  have e : {C : Matrix (Fin n) (Fin n) F // X * C = C} ≃
      (Fin n → Module.End.eigenspace (Matrix.toLin' X) 1) :=
    { toFun := fun C j => ⟨fun i => C.1 i j, by
        rw [Module.End.mem_eigenspace_iff, one_smul, Matrix.toLin'_apply]
        funext i
        have h := congrFun (congrFun C.2 i) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h⟩
      invFun := fun g => ⟨Matrix.of fun i j => (g j).1 i, by
        ext i j
        have h := (g j).2
        rw [Module.End.mem_eigenspace_iff, one_smul, Matrix.toLin'_apply] at h
        have h2 := congrFun h i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h2⟩
      left_inv := fun C => by
        ext i j
        rfl
      right_inv := fun g => by
        funext j
        ext i
        rfl }
  have hn : Nat.card (Fin n) = n := by simp
  rw [Nat.card_congr e, Nat.card_fun,
    Module.natCard_eq_pow_finrank (K := F) (V := Module.End.eigenspace (Matrix.toLin' X) 1),
    hn, ← pow_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_360516.main := by
  intro F _ _ n A B
  exact OMA.aux_mo_360516 F n (A * B)
