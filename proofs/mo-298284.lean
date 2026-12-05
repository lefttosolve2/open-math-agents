import OMAStatements.S_mo_298284

namespace D7Scaling

lemma whole : type_of% @OMA.S_mo_298284.main := by
  intro c f d hc hf
  constructor
  · have h := hf.mul (Real.hasStrictDerivAt_const_rpow hc (0:ℝ)).hasDerivAt
    convert! h using 1 <;> simp only [Real.rpow_zero,mul_one,one_mul]
  · intro hc1 hf0 heq
    have hl : Real.log c ≠ 0 := by
      intro hlog
      apply hc1
      calc
        c = Real.exp (Real.log c) := (Real.exp_log hc).symm
        _ = 1 := by rw [hlog,Real.exp_zero]
    have hm : f 0 * Real.log c = 0 := by linarith
    exact (mul_ne_zero hf0 hl) hm

end D7Scaling

theorem OMA.solution : type_of% @OMA.S_mo_298284.main := D7Scaling.whole
