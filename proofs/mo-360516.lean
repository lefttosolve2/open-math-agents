import OMAStatements.S_mo_360516

open OMA.S_mo_360516

theorem OMA.solution : type_of% @OMA.S_mo_360516.main := by
  classical
  intro F _ _ n A B
  let X : Matrix (Fin n) (Fin n) F := A * B
  let E : Submodule F (Fin n → F) :=
    Module.End.eigenspace (Matrix.toLin' X) (1 : F)
  change Nat.card {C : Matrix (Fin n) (Fin n) F // X * C = C} =
    Nat.card F ^ (n * Module.finrank F E)
  let e : {C : Matrix (Fin n) (Fin n) F // X * C = C} ≃ (Fin n → E) :=
    { toFun := fun C j =>
        ⟨fun i => C.1 i j, by
          change (fun i => C.1 i j) ∈
            Module.End.eigenspace (Matrix.toLin' X) (1 : F)
          rw [Module.End.mem_eigenspace_iff]
          ext i
          have h := congrFun (congrFun C.2 i) j
          simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using h⟩
      invFun := fun v =>
        let C : Matrix (Fin n) (Fin n) F := fun i j => (v j).1 i
        ⟨C, by
          ext i j
          change (X * C) i j = C i j
          rw [Matrix.mul_apply]
          have hmem : Matrix.toLin' X (v j).1 = (1 : F) • (v j).1 :=
            (Module.End.mem_eigenspace_iff).1 (v j).2
          have h := congrFun hmem i
          simpa [C, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using h⟩
      left_inv := by
        intro C
        apply Subtype.ext
        ext i j
        rfl
      right_inv := by
        intro v
        funext j
        apply Subtype.ext
        funext i
        rfl }
  rw [Nat.card_congr e]
  have : Fintype F := Fintype.ofFinite F
  have : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [Fintype.card_fun, Fintype.card_fin]
  have hcard : Fintype.card E = Fintype.card F ^ Module.finrank F E :=
    Module.card_eq_pow_finrank
  rw [hcard, ← pow_mul, Nat.mul_comm (Module.finrank F E) n]
