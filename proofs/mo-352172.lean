import OMAStatements.S_mo_352172

open OMA.S_mo_352172

theorem OMA.solution : type_of% @OMA.S_mo_352172.main := by
  intro t x
  refine ⟨?_, ?_, ?_, by ring⟩
  · have h1 : HasDerivAt (fun z : ℝ => x^3-3*z*x) (0 - 3*1*x) t :=
      (hasDerivAt_const t (x^3)).sub (((hasDerivAt_id' t).const_mul 3).mul_const x)
    have e : (-3*x : ℝ) = 0 - 3*1*x := by ring
    rw [e]; exact h1
  · have h1 : HasDerivAt (fun z : ℝ => z^3-3*t*z) (((3:ℕ):ℝ) * x^(3-1) - 3*t*1) x :=
      (hasDerivAt_pow 3 x).sub ((hasDerivAt_id' x).const_mul (3*t))
    have e : (3*x^2-3*t : ℝ) = ((3:ℕ):ℝ) * x^(3-1) - 3*t*1 := by norm_num
    rw [e]; exact h1
  · have h1 : HasDerivAt (fun z : ℝ => 3*z^2-3*t) (3 * (((2:ℕ):ℝ) * x^(2-1))) x :=
      ((hasDerivAt_pow 2 x).const_mul 3).sub_const (3*t)
    have e : (6*x : ℝ) = 3 * (((2:ℕ):ℝ) * x^(2-1)) := by norm_num; ring
    rw [e]; exact h1
