import OMAStatements.S_mo_370503
import Mathlib

open Complex OMA.S_mo_370503

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370503.main) := by
  intro h
  let z (x : ℝ) : ℂ := x
  have hz : HasDerivAt z (1 : ℂ) (0 : ℝ) := ofRealCLM.hasDerivAt
  have hp := (((hz.pow 3).div_const 3).add (hz.const_mul 1)).const_mul (I * 2)
  have hd : HasDerivAt (f 2 1 1) (I * 2) 0 := by
    have he := hp.cexp.const_mul (1 : ℂ)
    have hf : f 2 1 1 = fun y ↦ 1 * cexp (I * 2 * (((z ^ 3) y / 3) + 1 * z y)) := by
      funext y
      simp [f, z]
    rw [hf]
    simpa [z] using he
  have hbad := h 2 1 (Or.inl rfl) 1 0
  have hf0 : f 2 1 1 0 = 1 := by simp [f]
  rw [hd.deriv, hf0] at hbad
  norm_num at hbad
  have he : I * (2 : ℂ) * (I * 2) + 1 = -3 := by
    linear_combination (4 : ℂ) * Complex.I_sq
  rw [he] at hbad
  norm_num at hbad
