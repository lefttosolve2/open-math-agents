import OMAStatements.S_mo_404475

theorem OMA.solution : type_of% @OMA.S_mo_404475.main := by
  intro d
  rw [show Finset.Icc 1 2 = ({1,2} : Finset ℕ) by decide]
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    Nat.cast_one, Nat.cast_ofNat, one_pow, one_mul]
  rw [show 2*(Real.pi:ℂ)*Complex.I*(1/(2*2))=Real.pi/2*Complex.I by ring,
    show 2*(Real.pi:ℂ)*Complex.I*((2:ℂ)^2/(2*2))=2*Real.pi*Complex.I by ring,
    Complex.exp_pi_div_two_mul_I, Complex.exp_two_pi_mul_I, mul_one]
