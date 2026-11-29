import OMAStatements.S_mse_3142145

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mse_3142145.main := by
  refine ⟨Real.deriv_exp, ?_⟩
  rintro ⟨p,hp⟩
  have hf : (fun x => p.eval x) = Real.exp := funext hp
  have hD : p.derivative = p := by
    apply Polynomial.funext
    intro x
    have hd := (p.hasDerivAt x).deriv
    rw [hf, Real.deriv_exp] at hd
    exact hd.symm.trans (hp x).symm
  have hle := natDegree_derivative_le p
  rw [hD] at hle
  have hz : p.natDegree = 0 := by omega
  have hzero : p = 0 := hD.symm.trans (derivative_eq_zero.2 hz)
  have h := hp 0
  simp [hzero] at h