import OMAStatements.S_mo_228478
open OMA.S_mo_228478
namespace OMAAux_S_mo_228478

theorem main_aux :
    ∃ (b₁ b₂ z : ℝ × ℝ) (c₁ c₂ : ℝ), LLLReduced b₁ b₂ ∧ z = c₁ • b₁ + c₂ • b₂ ∧
      1 / 2 * Real.sqrt 2 * max (nrm b₁) (nrm b₂) <
        nrm ((⌊c₁⌋ : ℝ) • b₁ + (⌊c₂⌋ : ℝ) • b₂ - z) ∧
      1 / 2 * Real.sqrt 2 * max (nrm b₁) (nrm b₂) <
        nrm ((round c₁ : ℝ) • b₁ + (round c₂ : ℝ) • b₂ - z)  := by
  refine ⟨(1, 0), (1 / 2, 1), (3 / 4, 1 / 2), 1 / 2, 1 / 2, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · simp only [dot]
      norm_num
    · simp only [dot, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      norm_num
  · norm_num [Prod.ext_iff]
  · have m : max (nrm (1, 0)) (nrm (1 / 2, 1)) = Real.sqrt (5 / 4) := by
      have a : nrm (1, 0) = 1 := by simp [nrm, dot]
      have b : nrm (1 / 2, 1) = Real.sqrt (5 / 4) := by
        simp only [nrm, dot]
        norm_num
      rw [a, b]
      refine max_eq_right ?_
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have thr : 1 / 2 * Real.sqrt 2 * Real.sqrt (5 / 4) < Real.sqrt (13 / 16) := by
      rw [Real.lt_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      norm_num
    have f : (⌊(1 / 2 : ℝ)⌋ : ℝ) = 0 := by
      have : ⌊(1 / 2 : ℝ)⌋ = 0 := by
        rw [Int.floor_eq_iff]
        norm_num
      rw [this, Int.cast_zero]
    have r : (round (1 / 2 : ℝ) : ℝ) = 1 := by
      have : round (1 / 2 : ℝ) = 1 := by
        rw [round_eq, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Int.floor_one]
      rw [this, Int.cast_one]
    have n1 : nrm ((⌊(1 / 2 : ℝ)⌋ : ℝ) • ((1, 0) : ℝ × ℝ) + (⌊(1 / 2 : ℝ)⌋ : ℝ) • (1 / 2, 1) - (3 / 4, 1 / 2)) =
        Real.sqrt (13 / 16) := by
      rw [f]
      simp only [nrm, dot, zero_smul, add_zero, zero_sub, Prod.fst_neg, Prod.snd_neg]
      norm_num
    have n2 : nrm ((round (1 / 2 : ℝ) : ℝ) • ((1, 0) : ℝ × ℝ) + (round (1 / 2 : ℝ) : ℝ) • (1 / 2, 1) - (3 / 4, 1 / 2)) =
        Real.sqrt (13 / 16) := by
      rw [r]
      simp only [nrm, dot, one_smul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
      norm_num
    rw [m, n1, n2]
    exact ⟨thr, thr⟩
end OMAAux_S_mo_228478

theorem OMA.solution : type_of% @OMA.S_mo_228478.main := by exact @OMAAux_S_mo_228478.main_aux
