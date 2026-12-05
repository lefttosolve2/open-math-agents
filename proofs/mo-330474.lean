import OMAStatements.S_mo_330474

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have iden : ∀ m n : ℤ, (a*m-b*n)^2+(b*m+a*n)^2=(a^2+b^2)*(m^2+n^2) := fun m n => by ring
  have hab' : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg b]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg a]
  refine ⟨iden, fun m n hmn => ?_, fun m n h1 h2 => ?_⟩
  · have hmn' : 0 < m ^ 2 + n ^ 2 := by
      rcases hmn with h | h
      · have := pow_pos (abs_pos.mpr h) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg n]
      · have := pow_pos (abs_pos.mpr h) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg m]
    rw [iden]
    nlinarith
  · have h3 : (a^2+b^2)*(m^2+n^2) = 0 := by rw [← iden, h1, h2]; ring
    have h4 : m ^ 2 + n ^ 2 = 0 := (mul_eq_zero.mp h3).resolve_left hab'.ne'
    have hm : m ^ 2 = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
    have hn : n ^ 2 = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
    exact ⟨pow_eq_zero_iff two_ne_zero |>.mp hm, pow_eq_zero_iff two_ne_zero |>.mp hn⟩
