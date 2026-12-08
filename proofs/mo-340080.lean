import OMAStatements.S_mo_340080
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_340080.main := by
  intro F hF
  refine ⟨fun z => F z + Complex.sin ((Real.pi : ℂ) * z) ^ 2, ?_, ?_, ?_, ?_⟩
  · have h1 : Differentiable ℂ (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z)) :=
      Complex.differentiable_sin.comp (differentiable_id.const_mul (Real.pi : ℂ))
    exact hF.add (h1.pow 2)
  · intro h
    have h2 := congrFun h (1/2 : ℂ)
    have h3 : Complex.sin ((Real.pi : ℂ) * (1/2)) = 1 := by
      rw [mul_one_div]
      exact Complex.sin_pi_div_two
    simp only [h3] at h2
    have h4 : (1 : ℂ) = 0 := by linear_combination h2
    exact one_ne_zero h4
  · intro n
    have h5 : Complex.sin ((Real.pi : ℂ) * (n : ℂ)) = 0 := by
      rw [mul_comm]
      exact Complex.sin_int_mul_pi n
    simp [h5]
  · congr 1
    funext x
    have h6 : Complex.sin ((Real.pi : ℂ) * (-(x : ℂ) * Complex.I)) ^ 2
        = Complex.sin ((Real.pi : ℂ) * ((x : ℂ) * Complex.I)) ^ 2 := by
      have : (Real.pi : ℂ) * (-(x : ℂ) * Complex.I)
          = -((Real.pi : ℂ) * ((x : ℂ) * Complex.I)) := by ring
      rw [this, Complex.sin_neg, neg_sq]
    simp only [h6]
    ring
