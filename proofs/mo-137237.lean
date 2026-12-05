import OMAStatements.S_mo_137237
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137237.main) := by
  intro h
  have h1 := h 1 one_pos
  have hmem : OMA.S_mo_137237.expAtOrigin (1, Real.sqrt 3) ∈
      OMA.S_mo_137237.expAtOrigin '' {v : ℝ × ℝ | v.1 = 1} := ⟨(1, Real.sqrt 3), rfl, rfl⟩
  rw [h1] at hmem
  obtain ⟨_, _, hd⟩ := hmem
  have hr1 : Real.sqrt ((1 : ℝ) ^ 2 + (Real.sqrt 3) ^ 2) = 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [show (1 : ℝ) ^ 2 + 3 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hr2 : Real.sqrt ((2 * 1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 2 := by
    rw [show (2 * 1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [OMA.S_mo_137237.hyperbolicDist, OMA.S_mo_137237.expAtOrigin, hr1, hr2] at hd
  have hd' : Real.arcosh (Real.cosh 2) =
      Real.arcosh (Real.cosh 2 ^ 2 - Real.sinh 2 ^ 2 / 2) := by
    convert hd using 2 <;> ring
  have hc : (1 : ℝ) < Real.cosh 2 := Real.one_lt_cosh.2 (by norm_num)
  have hsq : Real.cosh 2 ^ 2 = Real.sinh 2 ^ 2 + 1 := Real.cosh_sq 2
  have hge : (1 : ℝ) ≤ Real.cosh 2 ^ 2 - Real.sinh 2 ^ 2 / 2 := by nlinarith
  have hcosh := congrArg Real.cosh hd'
  rw [Real.cosh_arcosh hc.le, Real.cosh_arcosh hge] at hcosh
  nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 hc)]
