import OMAStatements.S_mo_500098

-- `A = [[4, 15], [45, 169]]` has determinant `1` and `A ≡ A⁻¹ ≡ 4 I (mod 15)`, so
-- `A X A⁻¹ ≡ 16 X ≡ X`. But the `(0,0)` entries of `A` and `-A` are `4` and `-4 ≡ 11`, not `1`.

theorem OMA.solution : type_of% @OMA.S_mo_500098.main := by
  let A : GL (Fin 2) ℤ :=
    ⟨!![4, 15; 45, 169], !![169, -15; -45, 4], by decide, by decide⟩
  have hAinv : ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![169, -15; -45, 4] := rfl
  have hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![4, 15; 45, 169] := rfl
  refine ⟨A, fun X => ?_, fun B hB => ⟨?_, ?_⟩⟩
  · rw [hAinv, hA]
    have hmap : ∀ M N : Matrix (Fin 2) (Fin 2) ℤ,
        (M * N).map (Int.cast : ℤ → ZMod 15) =
          M.map (Int.cast : ℤ → ZMod 15) * N.map (Int.cast : ℤ → ZMod 15) :=
      fun M N => Matrix.map_mul (f := Int.castRingHom (ZMod 15))
    rw [hmap, hmap]
    have h1 : (!![4, 15; 45, 169] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod 15) =
        (4 : ZMod 15) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have h2 : (!![169, -15; -45, 4] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod 15) =
        (4 : ZMod 15) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [h1, h2, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    have : (4 : ZMod 15) * 4 = 1 := by decide
    rw [this, one_smul]
  · rintro rfl
    have := congrFun (congrFun hB 0) 0
    rw [hA] at this
    revert this
    decide
  · rintro rfl
    have := congrFun (congrFun hB 0) 0
    rw [Units.val_neg, hA] at this
    revert this
    decide
