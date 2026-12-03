import OMAStatements.S_mo_396878

open OMA.S_mo_396878 in
theorem OMA.solution : type_of% @OMA.S_mo_396878.main := by
  refine ⟨fun x y => ?_, fun a b c d => ?_⟩
  · ext <;> simp [qmul] <;> ring
  · constructor
    · intro h
      have hr := congrArg QuaternionAlgebra.re h
      have hi := congrArg QuaternionAlgebra.imI h
      have hj := congrArg QuaternionAlgebra.imJ h
      have hk := congrArg QuaternionAlgebra.imK h
      simp [examplePoly, qmul, cplx, qi, qj, qk] at hr hi hj hk
      have hr' : -c - (c * a + -(d * b)) + -a + 0 = (0:ℝ) := hr
      have hi' : d - (c * b + d * a) + -b + 0 = (0:ℝ) := hi
      have hj' : 0 - 0 + 0 + b = (0:ℝ) := hj
      have hk' : 0 - 0 + 0 + a = (0:ℝ) := hk
      have ha : a = 0 := by linarith
      have hb : b = 0 := by linarith
      subst ha hb
      have hc : c = 0 := by linarith
      subst hc
      refine ⟨rfl, rfl, rfl, by linarith⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      ext <;> simp [examplePoly, qmul, cplx, qi, qj, qk]
      · show (0:ℝ) - 0 + 0 + 0 = 0
        norm_num
      · show (0:ℝ) - 0 + 0 + 0 = 0
        norm_num
      · show (0:ℝ) - 0 + 0 + 0 = 0
        norm_num
      · show (0:ℝ) - 0 + 0 + 0 = 0
        norm_num
