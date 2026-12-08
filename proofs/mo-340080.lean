import OMAStatements.S_mo_340080

open OMA.S_mo_340080

theorem OMA.solution : type_of% @OMA.S_mo_340080.main := by
  intro F hF
  let H : ℂ → ℂ := fun z => Complex.sin (z * (Real.pi : ℂ)) ^ 2
  have hd : Differentiable ℂ H :=
    (Complex.differentiable_sin.comp (differentiable_id.mul_const _)).pow 2
  have hEven (z : ℂ) : H (-z) = H z := by
    dsimp [H]
    rw [neg_mul, Complex.sin_neg]
    ring
  refine ⟨fun z => F z + H z, hF.add hd, ?_, ?_, ?_⟩
  · intro he
    have hv := congrFun he (1 / 2 : ℂ)
    have hH : H (1 / 2 : ℂ) = 1 := by
      dsimp [H]
      rw [show (1 / 2 : ℂ) * (Real.pi : ℂ) = (Real.pi : ℂ) / 2 by ring,
        Complex.sin_pi_div_two]
      norm_num
    change F (1 / 2) + H (1 / 2) = F (1 / 2) at hv
    rw [hH] at hv
    have hh : (1 : ℂ) = 0 := add_left_cancel (hv.trans (add_zero _).symm)
    exact one_ne_zero hh
  · intro n
    simp [H, Complex.sin_int_mul_pi]
  · apply MeasureTheory.integral_congr_ae
    filter_upwards [] with x
    change Complex.I * ((F ((x : ℂ) * Complex.I) + H ((x : ℂ) * Complex.I)) -
      (F (-(x : ℂ) * Complex.I) + H (-(x : ℂ) * Complex.I))) / _ = _
    rw [neg_mul, hEven]
    rw [show F ((x : ℂ) * Complex.I) + H ((x : ℂ) * Complex.I) -
      (F (-((x : ℂ) * Complex.I)) + H ((x : ℂ) * Complex.I)) =
      F ((x : ℂ) * Complex.I) - F (-((x : ℂ) * Complex.I)) by ring]
