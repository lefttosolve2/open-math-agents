import OMAStatements.S_mo_360029
import Mathlib

-- Proof against a statement another account has sent (pull request 136829); not merged yet.

theorem OMA.solution : type_of% @OMA.S_mo_360029.main := by
  intro p F _ _ hp hcard χ hχ ψ
  have hJ : (∑ a : F, χ a * χ (1 - a)) = jacobiSum χ χ := rfl
  rw [hJ]
  split_ifs with h
  · have hinv : χ = χ⁻¹ := eq_inv_of_mul_eq_one_left h
    have hsq : IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff, hcard]
      rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk
        have : (k + k) ^ 2 = 4 * (k * k) := by ring
        rw [this]
        omega
      · subst hk
        have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
        rw [this]
        omega
    obtain ⟨y, hy⟩ := hsq
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have hneg : χ (-1) = 1 := by
      rw [hy, map_mul]
      have h1 : (χ * χ) y = χ y * χ y := MulChar.coeToFun_mul χ χ ▸ rfl
      rw [← h1, h, MulChar.one_apply (Ne.isUnit hy0)]
    conv_lhs => rw [show jacobiSum χ χ = jacobiSum χ χ⁻¹ by rw [← hinv]]
    rw [jacobiSum_nontrivial_inv hχ, hneg]
  · have hc : ((Fintype.card F : ℕ) : ℂ) ≠ 0 := by
      rw [hcard]
      exact_mod_cast (pow_pos hp.pos 2).ne'
    rw [jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hc h
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F), sq]
