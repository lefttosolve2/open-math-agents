import OMAStatements.S_mo_339499

theorem OMA.solution : type_of% @OMA.S_mo_339499.main := by
  intro hmain
  let A : Subalgebra (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    { carrier := {M | M 1 0 = 0}
      mul_mem' := fun {M N} hM hN => by
        show (M * N) 1 0 = 0
        simp [Matrix.mul_apply, Fin.sum_univ_two, show M 1 0 = 0 from hM, show N 1 0 = 0 from hN]
      add_mem' := fun {M N} hM hN => by
        show (M + N) 1 0 = 0
        simp [show M 1 0 = 0 from hM, show N 1 0 = 0 from hN]
      algebraMap_mem' := fun r => by
        show algebraMap (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) r 1 0 = 0
        simp [Matrix.algebraMap_matrix_apply] }
  have : FiniteDimensional (ZMod 2) A :=
    FiniteDimensional.of_injective A.val.toLinearMap Subtype.val_injective
  have hsurj : Function.Surjective A.val := by
    refine hmain (ZMod 2) A (Matrix (Fin 2) (Fin 2) (ZMod 2)) A.val ?_
    intro C _ g h hgh
    let e00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 0]
    let e01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]
    let e10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 0; 1, 0]
    let e11 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 0; 0, 1]
    have hA : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M 1 0 = 0 → g M = h M := fun M hM =>
      congrArg (fun f : A →+* C => f ⟨M, hM⟩) hgh
    have h00 : g e00 = h e00 := hA e00 (by simp [e00])
    have h01 : g e01 = h e01 := hA e01 (by simp [e01])
    have h11 : g e11 = h e11 := hA e11 (by simp [e11])
    have h10 : g e10 = h e10 := by
      have hm1 : e10 * e00 = e10 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [e10, e00, Matrix.mul_apply, Fin.sum_univ_two]
      have hm2 : e01 * e10 = e00 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [e01, e10, e00, Matrix.mul_apply, Fin.sum_univ_two]
      have hm3 : e10 * e01 = e11 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [e10, e01, e11, Matrix.mul_apply, Fin.sum_univ_two]
      have hm4 : e11 * e10 = e10 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e10, Matrix.mul_apply, Fin.sum_univ_two]
      calc g e10 = g (e10 * e00) := by rw [hm1]
        _ = g e10 * g e00 := map_mul g _ _
        _ = g e10 * h e00 := by rw [h00]
        _ = g e10 * h (e01 * e10) := by rw [hm2]
        _ = g e10 * (h e01 * h e10) := by rw [map_mul]
        _ = (g e10 * h e01) * h e10 := (mul_assoc _ _ _).symm
        _ = (g e10 * g e01) * h e10 := by rw [h01]
        _ = g (e10 * e01) * h e10 := by rw [← map_mul]
        _ = g e11 * h e10 := by rw [hm3]
        _ = h e11 * h e10 := by rw [h11]
        _ = h (e11 * e10) := (map_mul h _ _).symm
        _ = h e10 := by rw [hm4]
    ext M
    have hdecomp : M = (if M 0 0 = 1 then e00 else 0) + (if M 0 1 = 1 then e01 else 0) +
        (if M 1 0 = 1 then e10 else 0) + (if M 1 1 = 1 then e11 else 0) := by
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      have hite : ∀ (p : Prop) [Decidable p] (X : Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Fin 2),
          (if p then X else 0) i j = if p then X i j else 0 := by
        intro p _ X i j; split_ifs <;> rfl
      ext i j
      fin_cases i <;> fin_cases j
      · rcases hz2 (M 0 0) with hM | hM <;> simp [hM, hite, e00, e01, e10, e11]
      · rcases hz2 (M 0 1) with hM | hM <;> simp [hM, hite, e00, e01, e10, e11]
      · rcases hz2 (M 1 0) with hM | hM <;> simp [hM, hite, e00, e01, e10, e11]
      · rcases hz2 (M 1 1) with hM | hM <;> simp [hM, hite, e00, e01, e10, e11]
    rw [hdecomp]
    simp only [map_add]
    congr 1; congr 1; congr 1
    · split_ifs <;> simp [h00]
    · split_ifs <;> simp [h01]
    · split_ifs <;> simp [h10]
    · split_ifs <;> simp [h11]
  obtain ⟨⟨M, hM⟩, hMeq⟩ := hsurj !![0, 0; 1, 0]
  have h10 : M 1 0 = 1 := by
    simpa using congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod 2) => X 1 0) hMeq
  exact absurd (hM.symm.trans h10) (by decide)
