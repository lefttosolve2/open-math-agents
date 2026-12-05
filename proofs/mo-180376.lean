import OMAStatements.S_mo_180376

open OMA.S_mo_180376

theorem OMA.solution : type_of% @OMA.S_mo_180376.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ _ _
    let e : (A × B) ≃ (Additive B × A) :=
      { toFun := fun x => (Additive.ofMul x.2, x.2⁻¹ • x.1)
        invFun := fun y => (y.1.toMul • y.2, y.1.toMul)
        left_inv := fun x => by simp [smul_smul]
        right_inv := fun y => by
          refine Prod.ext ?_ ?_
          · rfl
          · change y.1.toMul⁻¹ • (y.1.toMul • y.2) = y.2
            rw [smul_smul, inv_mul_cancel, one_smul] }
    refine ⟨e, fun x y => ⟨rfl, ?_⟩⟩
    change (x.2 * y.2)⁻¹ • (y.2 • x.1 + x.2 • y.1) =
      x.2⁻¹ • x.1 + y.2⁻¹ • y.1
    simp only [smul_add, smul_smul]
    rw [show (x.2 * y.2)⁻¹ * y.2 = x.2⁻¹ by rw [mul_inv_rev, mul_right_comm, inv_mul_cancel, one_mul],
      show (x.2 * y.2)⁻¹ * x.2 = y.2⁻¹ by group]
  · intro R M _ _ _
    let e : (M × R) ≃ TrivSqZeroExt R M :=
      { toFun := fun x => (x.2, x.1)
        invFun := fun y => (y.snd, y.fst)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨e, fun x y => ?_⟩
    apply TrivSqZeroExt.ext
    · rfl
    · change y.2 • x.1 + x.2 • y.1 = x.2 • y.1 + y.2 • x.1
      exact add_comm _ _
  · intro A B _ _ _
    let ι := MonoidAlgebra.of ℕ B
    let f (x : A × B) : TrivSqZeroExt (MonoidAlgebra ℕ B) A := (ι x.2, x.1)
    refine ⟨f, ?_, ?_⟩
    · intro x y h
      apply Prod.ext
      · exact congrArg TrivSqZeroExt.snd h
      · exact MonoidAlgebra.of_injective (congrArg TrivSqZeroExt.fst h)
    · intro x y
      have hs (b : B) (a : A) : (extendAction A B (ι b)) a = b • a := by
        simp [extendAction, ι]
        rfl
      apply TrivSqZeroExt.ext
      · exact map_mul ι _ _
      · change y.2 • x.1 + x.2 • y.1 =
          (extendAction A B (ι x.2)) y.1 + (extendAction A B (ι y.2)) x.1
        rw [hs, hs, add_comm]
