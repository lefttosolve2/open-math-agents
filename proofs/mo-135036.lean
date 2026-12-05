import OMAStatements.S_mo_135036

theorem OMA.solution : type_of% @OMA.S_mo_135036.main := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro x t ht ht'
    have hx (y : ℝ) : deriv (fun y : ℝ => 10 + (1-t) * Real.arctan y) y =
        (1-t) / (1+y^2) := by
      simpa [div_eq_mul_inv] using (((Real.hasDerivAt_arctan' y).const_mul (1-t)).const_add 10).deriv
    have hxx : deriv (deriv (fun y : ℝ => 10+(1-t)*Real.arctan y)) x =
        -(2*x*(1-t))/(1+x^2)^2 := by
      rw [show deriv (fun y : ℝ => 10+(1-t)*Real.arctan y) = _ from funext hx]
      have h := ((hasDerivAt_id x).pow 2).const_add 1
      have e := (h.inv (by dsimp; positivity)).const_mul (1-t)
      convert e.deriv using 1
      · apply congrArg (fun g : ℝ → ℝ => deriv g x)
        funext y
        simp only [div_eq_mul_inv, Pi.inv_apply, Pi.pow_apply, id_eq]
      · dsimp
        ring
    have htF : deriv (fun t : ℝ => 10+(1-t)*Real.arctan x) t = -Real.arctan x := by
      simpa using ((((hasDerivAt_id t).const_sub 1).mul_const (Real.arctan x)).const_add 10).deriv
    have ha : |Real.arctan x| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x, Real.pi_lt_four]
    have hb : |1-t| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have hc : |(1-t)*Real.arctan x| ≤ 4 := by
      rw [abs_mul]
      exact (mul_le_mul hb ha (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hden : 10+(1-t)*Real.arctan x ≠ 0 := by have := (abs_le.mp hc).1; linarith
    rw [hxx, htF, div_mul_cancel₀ _ hden]
    ring
  · intro x y h
    simpa using add_le_add_left (Real.arctan_mono h) 10
  · intro t _ _ x y h
    exact neg_le_neg (Real.arctan_mono h)
  · intro h
    have he := h (show (0:ℝ) ≤ 1 by norm_num)
    norm_num [Real.arctan_one] at he
    linarith [Real.pi_pos]
