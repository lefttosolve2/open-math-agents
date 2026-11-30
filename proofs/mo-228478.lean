import OMAStatements.S_mo_228478

-- Problem: Lenstra's integer programming algorithm: Finding a lattice point "near the center"
-- (MathOverflow 228478)
-- Credit: @yhay81
-- b₁ = (1, 0), b₂ = (1/2, 1) (μ = 1/2, ‖b₂*‖^2 = 1 ≥ 1/2), z = (49/100)(b₁ + b₂). Floor and
-- rounding of 49/100 are both 0, so v = 0 and ‖v - z‖^2 = 31213/40000 > 5/8 = the bound squared.

namespace OMA.P228478

open OMA.S_mo_228478

theorem sol :
    ∃ (b₁ b₂ z : ℝ × ℝ) (c₁ c₂ : ℝ), LLLReduced b₁ b₂ ∧ z = c₁ • b₁ + c₂ • b₂ ∧
      1 / 2 * Real.sqrt 2 * max (nrm b₁) (nrm b₂) <
        nrm ((⌊c₁⌋ : ℝ) • b₁ + (⌊c₂⌋ : ℝ) • b₂ - z) ∧
      1 / 2 * Real.sqrt 2 * max (nrm b₁) (nrm b₂) <
        nrm ((round c₁ : ℝ) • b₁ + (round c₂ : ℝ) • b₂ - z) := by
  have hfl : ⌊(49 / 100 : ℝ)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]; constructor <;> norm_num
  have hro : round (49 / 100 : ℝ) = 0 := by
    rw [round_eq, Int.floor_eq_zero_iff]; constructor <;> norm_num
  have h1 : nrm ((1 : ℝ), (0 : ℝ)) = 1 := by
    simp [nrm, dot]
  have h2 : nrm ((1 / 2 : ℝ), (1 : ℝ)) = Real.sqrt (5 / 4) := by
    simp only [nrm, dot]; norm_num
  have hmax : max (nrm ((1 : ℝ), (0 : ℝ))) (nrm ((1 / 2 : ℝ), (1 : ℝ))) = Real.sqrt (5 / 4) := by
    rw [h1, h2]
    apply max_eq_right
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hz : nrm (-((147 / 200 : ℝ), (49 / 100 : ℝ))) = Real.sqrt (31213 / 40000) := by
    simp only [nrm, dot, Prod.fst_neg, Prod.snd_neg]; norm_num
  have hbound : 1 / 2 * Real.sqrt 2 * Real.sqrt (5 / 4) < Real.sqrt (31213 / 40000) := by
    rw [Real.lt_sqrt (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hv : ∀ a b : ℤ, a = 0 → b = 0 →
      ((a : ℝ) • ((1 : ℝ), (0 : ℝ)) + (b : ℝ) • ((1 / 2 : ℝ), (1 : ℝ)) -
        ((147 / 200 : ℝ), (49 / 100 : ℝ))) = -((147 / 200 : ℝ), (49 / 100 : ℝ)) := by
    rintro a b rfl rfl; simp
  refine ⟨(1, 0), (1 / 2, 1), (147 / 200, 49 / 100), 49 / 100, 49 / 100, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · simp only [dot]; norm_num [abs_of_pos]
    · simp only [dot, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul]; norm_num
  · ext <;> simp <;> norm_num
  · rw [hmax, hv _ _ hfl hfl, hz]; exact hbound
  · rw [hmax, hv _ _ hro hro, hz]; exact hbound

end OMA.P228478

theorem OMA.solution : type_of% @OMA.S_mo_228478.main := OMA.P228478.sol
