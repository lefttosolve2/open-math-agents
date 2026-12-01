import OMAStatements.S_mo_268574
import Mathlib

lemma sigq_aux (v : Fin (1+2) → ℤ) :
    OMA.S_mo_268574.qf (OMA.S_mo_268574.signatureMatrix 1 2) v
      = (v 0 : ℝ)^2 - (v 1 : ℝ)^2 - (v 2 : ℝ)^2 := by
  simp [OMA.S_mo_268574.qf, OMA.S_mo_268574.signatureMatrix, Matrix.mulVec_diagonal,
    dotProduct, Fin.sum_univ_succ] <;> ring

lemma diagq_aux (t : ℝ) (v : Fin (1+2) → ℤ) :
    OMA.S_mo_268574.qf (Matrix.diagonal fun i : Fin (1+2) => if (i:ℕ) = 0 then (t^2)⁻¹ else t) v
      = (t^2)⁻¹ * (v 0 : ℝ)^2 + t * (v 1 : ℝ)^2 + t * (v 2 : ℝ)^2 := by
  simp [OMA.S_mo_268574.qf, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_succ] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268574.main) := by
  rintro ⟨B, h⟩
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, 1 < t ∧ B 1 2 < t :=
    ⟨max (B 1 2) 1 + 1, lt_of_le_of_lt (le_max_right _ _) (lt_add_one _),
      lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)⟩
  have ht0 : 0 < t := by linarith
  have ht0' : t ≠ 0 := ne_of_gt ht0
  have hd : ∀ i : Fin (1+2), 0 < (if (i:ℕ) = 0 then (t^2)⁻¹ else t) := by
    intro i
    split_ifs <;> positivity
  have hpd : (Matrix.diagonal fun i : Fin (1+2) => if (i:ℕ) = 0 then (t^2)⁻¹ else t).PosDef := by
    first
      | exact Matrix.posDef_diagonal_iff.mpr hd
      | exact Matrix.PosDef.diagonal hd
  have hdetA : (Matrix.diagonal fun i : Fin (1+2) => if (i:ℕ) = 0 then (t^2)⁻¹ else t).det = 1 := by
    rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_succ] <;> field_simp
  have hdet : (OMA.S_mo_268574.signatureMatrix 1 2).det = 1 := by
    simp [OMA.S_mo_268574.signatureMatrix, Matrix.det_diagonal, Fin.prod_univ_succ]
  obtain ⟨v, hv, hnull, hle⟩ := h 1 2 le_rfl (by norm_num) hdet _ hpd hdetA
  rw [sigq_aux] at hnull
  rw [diagq_aux] at hle
  have hn : (v 0)^2 = (v 1)^2 + (v 2)^2 := by
    have h' : ((v 0:ℤ):ℝ)^2 = ((v 1:ℤ):ℝ)^2 + ((v 2:ℤ):ℝ)^2 := by linarith
    exact_mod_cast h'
  have key : 1 ≤ (v 1)^2 + (v 2)^2 := by
    by_contra hlt
    push_neg at hlt
    have hb2 : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have hc2 : v 2 ^ 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have ha2 : v 0 ^ 2 = 0 := by rw [hn, hb2, hc2]; norm_num
    have hb := pow_eq_zero_iff (two_ne_zero) |>.mp hb2
    have hc := pow_eq_zero_iff (two_ne_zero) |>.mp hc2
    have ha := pow_eq_zero_iff (two_ne_zero) |>.mp ha2
    apply hv
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have key' : (1:ℝ) ≤ (v 1 : ℝ)^2 + (v 2 : ℝ)^2 := by exact_mod_cast key
  have h0 : 0 ≤ (t^2)⁻¹ * (v 0 : ℝ)^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key' ht0.le]
