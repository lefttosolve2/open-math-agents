import OMAStatements.S_mse_1956433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1956433.main := by
  rintro ⟨p, hp⟩
  have hder : Polynomial.derivative p = p := by
    apply Polynomial.funext
    intro x
    have h1 : HasDerivAt (fun x => p.eval x) ((Polynomial.derivative p).eval x) x := p.hasDerivAt x
    have h2 : HasDerivAt (fun x => p.eval x) (Real.exp x) x := by
      have hf : (fun x => p.eval x) = Real.exp := funext hp
      rw [hf]
      exact Real.hasDerivAt_exp x
    rw [h1.unique h2, hp]
  have hne : p ≠ 0 := by
    intro h0
    have h := hp 0
    rw [h0, Polynomial.eval_zero, Real.exp_zero] at h
    norm_num at h
  by_cases hd : p.natDegree = 0
  · have h0 : Polynomial.derivative p = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C]
    exact hne (hder.symm.trans h0)
  · have h := Polynomial.natDegree_derivative_lt hd
    rw [hder] at h
    exact lt_irrefl _ h
