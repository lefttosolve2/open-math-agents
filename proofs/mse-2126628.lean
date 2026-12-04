import OMAStatements.S_mse_2126628
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2126628.main := by
  intro ⟨p, hp⟩
  have hf : (fun x => p.eval x) = Real.exp := funext hp
  have hd : ∀ x, p.derivative.eval x = p.eval x := by
    intro x
    rw [← Polynomial.deriv, hf, Real.deriv_exp, hp]
  have hpd : Polynomial.derivative p = p := Polynomial.funext hd
  have hp0 : p ≠ 0 := by
    intro h0
    have := hp 0
    rw [h0] at this
    simp at this
  by_cases hn : p.natDegree = 0
  · have := Polynomial.derivative_of_natDegree_zero hn
    rw [hpd] at this
    exact hp0 this
  · have := Polynomial.natDegree_derivative_lt hn
    rw [hpd] at this
    exact lt_irrefl _ this
