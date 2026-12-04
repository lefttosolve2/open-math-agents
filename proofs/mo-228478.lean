import OMAStatements.S_mo_228478
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_228478 (dot nrm LLLReduced)

theorem OMA.solution : type_of% @OMA.S_mo_228478.main := by
  let b₁ : ℝ × ℝ := (1, 0)
  let b₂ : ℝ × ℝ := (1 / 2, 3 / 4)
  let c : ℝ := 9 / 20
  let z : ℝ × ℝ := c • b₁ + c • b₂
  have hb1 : nrm b₁ = 1 := by
    dsimp only [nrm, dot, b₁]
    norm_num
  have hb2 : nrm b₂ ≤ 1 := by
    rw [nrm, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    dsimp only [dot, b₂]
    norm_num
  have hmax : max (nrm b₁) (nrm b₂) = 1 := by
    rw [hb1]
    exact max_eq_left hb2
  have hfl : ⌊c⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num [c], by norm_num [c]⟩
  have hrd : round c = 0 := by
    rw [round_eq_zero_iff, Set.mem_Ico]
    exact ⟨by norm_num [c], by norm_num [c]⟩
  have hlt : 1 / 2 * Real.sqrt 2 * max (nrm b₁) (nrm b₂) <
      nrm ((0 : ℝ) • b₁ + (0 : ℝ) • b₂ - z) := by
    have hnn : 0 ≤ 1 / 2 * Real.sqrt 2 * 1 :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)) (by norm_num)
    rw [hmax, nrm, Real.lt_sqrt hnn]
    have hsq : (1 / 2 * Real.sqrt 2 * 1) ^ 2 = 1 / 2 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [mul_one, mul_pow, h2]
      norm_num
    have hdot : dot ((0 : ℝ) • b₁ + (0 : ℝ) • b₂ - z) ((0 : ℝ) • b₁ + (0 : ℝ) • b₂ - z) =
        3645 / 6400 := by
      simp only [dot, z, b₁, b₂, c, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      norm_num
    rw [hsq, hdot]
    norm_num
  refine ⟨b₁, b₂, z, c, c, ?_, rfl, ?_, ?_⟩
  · refine ⟨by dsimp only [b₁, b₂]; norm_num, ?_, ?_⟩
    · dsimp only [dot, b₁, b₂]
      norm_num
    · simp only [dot, b₁, b₂, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      norm_num
  · rw [hfl, Int.cast_zero]
    exact hlt
  · rw [hrd, Int.cast_zero]
    exact hlt
