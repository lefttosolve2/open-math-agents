import OMAStatements.S_mo_360029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360029.main := by
  intro p F _ _ hp hcard χ hχ
  intro ψ
  have hJ : (∑ a : F, χ a * χ (1 - a)) = jacobiSum χ χ := rfl
  rw [hJ]
  by_cases h2 : χ * χ = 1
  · rw [if_pos h2]
    have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right h2
    have h1 := jacobiSum_nontrivial_inv hχ
    rw [hinv] at h1
    rw [h1]
    have hsq : IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff, hcard, Nat.pow_mod]
      have h4 : p % 4 < 4 := Nat.mod_lt p (by norm_num)
      interval_cases (p % 4) <;> simp
    obtain ⟨a, ha⟩ := hsq
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ha
      exact neg_ne_zero.2 one_ne_zero ha
    rw [ha, map_mul, ← MulChar.mul_apply, h2, MulChar.one_apply (isUnit_iff_ne_zero.2 ha0)]
  · rw [if_neg h2]
    have hprim : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
    have hc : ((Fintype.card F : ℕ) : ℂ) ≠ 0 := by
      rw [hcard]
      exact_mod_cast (pow_pos hp.pos 2).ne'
    rw [jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hc h2 hprim, sq]
