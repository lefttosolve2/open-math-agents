import OMAReductions.R_Green50_green_50_R1
import Mathlib

-- READY step Green50.green_50.R1.H1 | PR 117373 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Green50_green_50_R1.H1 := by
  rintro ⟨C, hC, H⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
  intro n A hA α
  obtain ⟨W, v, hsub, hineq⟩ := H n A hA
  refine ⟨W, v, hsub, ?_⟩
  have hcardA : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hcardF : (Fintype.card (𝔽₂ n) : ℝ) = 2 ^ n := by
    simp [𝔽₂, Fintype.card_fun, ZMod.card]
  have hα : α = (A.card : ℝ) / 2 ^ n := by
    show (A.dens : ℝ) = _
    rw [Finset.dens]; push_cast; rw [hcardF]
  have hineqR : (2 : ℝ) ^ n * (A.card : ℝ) ^ C ≤ 2 ^ (Module.finrank (ZMod 2) W + C * n) := by
    exact_mod_cast hineq
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hineqR
  have h22 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  rw [Real.logb_mul (by positivity) (by positivity)] at hlog
  simp only [Real.logb_pow, h22] at hlog
  have h1 : Real.logb 2 (1 / α) = n - Real.logb 2 (A.card : ℝ) := by
    rw [hα, one_div_div, Real.logb_div (by positivity) hcardA.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    simp
  rw [h1]
  push_cast at hlog
  linarith
