import OMAStatements.S_mo_180380

theorem OMA.solution : type_of% @OMA.S_mo_180380.main := by
  intro a T o
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε t
    have h1 := (hasDerivAt_const t a).mul (hasDerivAt_id t)
    have h2 := (((hasDerivAt_const t T).mul ((hasDerivAt_id t).pow 2)).div_const 2).sub (((hasDerivAt_id t).pow 3).div_const 3)
    have h := (h1.add ((hasDerivAt_const t ε).mul h2)).exp
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id_eq] at h
    convert h using 1 <;> (try simp only [id_eq]) <;> first | rfl | (ext z; ring) | ring
  · intro ε
    simp
  · constructor <;> ring
  · have h := ((hasDerivAt_const (0 : ℝ) (a*T)).add ((hasDerivAt_id (0 : ℝ)).mul_const (T*T^2/2 - T^3/3))).exp
    have ho := (hasDerivAt_const (0 : ℝ) o).mul h
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id_eq, zero_mul, add_zero] at ho
    convert ho using 1 <;> (try simp only [id_eq, zero_mul, add_zero]) <;> first | rfl | (ext z; ring) | ring