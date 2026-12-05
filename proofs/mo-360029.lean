import OMAStatements.S_mo_360029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360029.main := by
  intro p F _ _ hp hcard χ hχ
  intro ψ
  have hJ : (∑ a : F, χ a * χ (1 - a)) = jacobiSum χ χ := rfl
  rw [hJ]
  split_ifs with h
  · have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_left h
    have h1 := jacobiSum_nontrivial_inv hχ
    rw [hinv] at h1
    rw [h1]
    have hsq : IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff, hcard]
      have h5 : p ^ 2 % 4 = 0 ∨ p ^ 2 % 4 = 1 := by
        have h4 : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
        rcases h4 with h4 | h4 | h4 | h4 <;> simp [pow_two, Nat.mul_mod, h4]
      omega
    obtain ⟨y, hy⟩ := hsq
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have hχm1 : χ (-1) = 1 := by
      calc χ (-1) = χ (y * y) := by rw [hy]
        _ = χ y * χ y := map_mul χ y y
        _ = (χ * χ) y := (MulChar.mul_apply χ χ y).symm
        _ = (1 : MulChar F ℂ) y := by rw [h]
        _ = 1 := MulChar.one_apply (Ne.isUnit hy0)
    rw [hχm1]
  · have hc : ((Fintype.card F : ℕ) : ℂ) ≠ 0 := by
      rw [hcard]
      exact_mod_cast pow_ne_zero 2 hp.ne_zero
    have h2 := jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hc h
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)
    rw [sq]
    exact h2
