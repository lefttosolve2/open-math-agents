import OMAStatements.S_arxiv_2509_06152

namespace OMA.P_arxiv_2509_06152

theorem partA : ∀ s : ℂ, (Real.pi : ℂ) ^ (-s) * Complex.Gamma (s / 2) * Complex.Gamma ((s + 1) / 2) =
      2 * (Real.sqrt Real.pi : ℂ) * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s := by
  intro s
  have h := Complex.Gamma_mul_Gamma_add_half (s / 2)
  have e1 : (s + 1) / 2 = s / 2 + 1 / 2 := by ring
  have e2 : 2 * (s / 2) = s := by ring
  rw [e2] at h
  have e3 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  have e4 : (2 * Real.pi : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
    have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num) Real.pi_pos.le (-s)
    push_cast at this
    exact this
  rw [e1, mul_assoc, h, e3, e4]
  ring

theorem partB : Real.Gamma (2 / 3) * Real.Gamma (1 / 3) = 2 * Real.pi / Real.sqrt 3 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  have e : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  rw [e] at h
  have e2 : Real.pi * (1 / 3) = Real.pi / 3 := by ring
  rw [e2, Real.sin_pi_div_three] at h
  rw [mul_comm, h]
  have : Real.sqrt 3 ≠ 0 := by positivity
  field_simp

end OMA.P_arxiv_2509_06152

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06152.main :=
  ⟨OMA.P_arxiv_2509_06152.partA, OMA.P_arxiv_2509_06152.partB⟩
