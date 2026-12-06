import OMAStatements.S_mo_262560

theorem OMA.solution : type_of% @OMA.S_mo_262560.main := by
  intro A B hA hB
  have key : ∀ z : ℂ, ‖z‖ = 1 → Complex.exp (↑z.arg * Complex.I) = z := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      norm_num at hz
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos : Real.cos z.arg = z.re := by
      rw [Complex.cos_arg hz0, hz, div_one]
    have hsin : Real.sin z.arg = z.im := by
      rw [Complex.sin_arg z, hz, div_one]
    rw [hcos, hsin]
    apply Complex.ext <;> simp
  refine ⟨fun t => Complex.exp (↑((1 - t) * A.arg + t * B.arg) * Complex.I), ?_, ?_, ?_, ?_⟩
  · apply Complex.continuous_exp.comp
    continuity
  · show Complex.exp (↑((1 - (0:ℝ)) * A.arg + (0:ℝ) * B.arg) * Complex.I) = A
    have h0 : (1 - (0:ℝ)) * A.arg + (0:ℝ) * B.arg = A.arg := by ring
    rw [h0]
    exact key A hA
  · show Complex.exp (↑((1 - (1:ℝ)) * A.arg + (1:ℝ) * B.arg) * Complex.I) = B
    have h1 : (1 - (1:ℝ)) * A.arg + (1:ℝ) * B.arg = B.arg := by ring
    rw [h1]
    exact key B hB
  · intro t
    exact Complex.norm_exp_ofReal_mul_I _
