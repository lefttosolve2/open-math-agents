import OMAStatements.S_mo_228478
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228478.main := by
  open OMA.S_mo_228478 in
  let t : ℝ := 9/20
  let b₁ : ℝ×ℝ := (1,0)
  let b₂ : ℝ×ℝ := (1/2,1)
  let z := t • b₁ + t • b₂
  have hf : ⌊t⌋ = (0 : ℤ) := Int.floor_eq_zero_iff.2 (by norm_num [t])
  have hr : round t = (0 : ℤ) := round_eq_zero_iff.2 (by norm_num [t])
  have hm : max (nrm b₁) (nrm b₂) = Real.sqrt (5/4) := by
    have h : Real.sqrt 1 ≤ Real.sqrt (5/4) := Real.sqrt_le_sqrt (by norm_num)
    change max (Real.sqrt (1*1 + 0*0)) (Real.sqrt (1/2*(1/2)+1*1)) = _
    rw [show (1*1+0*0 : ℝ) = 1 by norm_num,
      show (1/2*(1/2)+1*1 : ℝ) = 5/4 by norm_num, max_eq_right h]
  have hd : nrm (-z) = Real.sqrt (1053 / 1600) := by
    norm_num [nrm,dot,z,t,b₁,b₂,smul_eq_mul]
  have bound : 1/2 * Real.sqrt 2 * max (nrm b₁) (nrm b₂) < nrm (-z) := by
    rw [hm,hd]
    have h₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h₅ := Real.sq_sqrt (show (0 : ℝ) ≤ 5/4 by norm_num)
    have h₁ := Real.sq_sqrt (show (0 : ℝ) ≤ 1053/1600 by norm_num)
    have hs : (1/2 * Real.sqrt 2 * Real.sqrt (5/4))^2 < (Real.sqrt (1053/1600))^2 := by
      rw [mul_pow,mul_pow,h₂,h₅,h₁]
      norm_num
    nlinarith [Real.sqrt_nonneg (1053/1600),
      show 0 ≤ 1/2 * Real.sqrt 2 * Real.sqrt (5/4) by positivity]
  refine ⟨b₁,b₂,z,t,t,?_,rfl,?_,?_⟩
  · norm_num [LLLReduced,dot,b₁,b₂,smul_eq_mul]
  · simpa [hf] using bound
  · simpa [hr] using bound
