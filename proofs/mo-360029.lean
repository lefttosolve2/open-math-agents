import OMAStatements.S_mo_360029

theorem OMA.solution : type_of% @OMA.S_mo_360029.main := by
  classical
  intro p F _ _ _ hcard χ hχ
  dsimp only
  change jacobiSum χ χ = _
  split_ifs with h
  · have hinv : χ = χ⁻¹ := by
      calc
        χ = χ * χ * χ⁻¹ := by simp [mul_assoc]
        _ = χ⁻¹ := by rw [h, one_mul]
    have hs : IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff, hcard, Nat.pow_mod]
      have hb := Nat.mod_lt p (by decide : 0 < 4)
      interval_cases (p % 4) <;> decide
    obtain ⟨x, hx⟩ := hs
    have hxunit : IsUnit x := by
      apply isUnit_iff_ne_zero.mpr
      intro hz
      simp [hz] at hx
    have hval : χ (-1) = 1 := by
      rw [hx, map_mul]
      simpa [MulChar.mul_apply, MulChar.one_apply hxunit] using congrArg (fun g : MulChar F ℂ => g x) h
    exact (congrArg (jacobiSum χ) hinv).trans ((jacobiSum_nontrivial_inv hχ).trans (by simp [hval]))
  · rw [pow_two]
    exact jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum
      (by exact_mod_cast Fintype.card_ne_zero) h
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)
