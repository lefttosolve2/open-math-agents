import OMAStatements.S_mo_243301

-- Proof against a statement another account has sent (pull request 160347); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243301.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by
  intro lambda u₀
  refine ⟨by simp, ?_, ?_⟩
  · intro t
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * lambda * (s : ℂ)) (Complex.I * lambda) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (lambda : ℂ)))
    have h2 := (h1.cexp).mul_const u₀
    exact h2.congr_deriv (by ring)
  · intro t
    rw [norm_mul, Complex.norm_exp]
    have : (Complex.I * lambda * (t : ℂ)).re = 0 := by simp
    rw [this, Real.exp_zero, one_mul]
