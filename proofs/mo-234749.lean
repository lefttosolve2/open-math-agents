import OMAStatements.S_mo_234749

theorem OMA.solution : type_of% @OMA.S_mo_234749.main := by
  intro A B C D hAB hCD
  have hfactor : ∀ t : ℝ, ((1-t) • A + t • C) * ((1-t) • B + t • D) -
      ((1-t) • B + t • D) * ((1-t) • A + t • C) =
      (t * (1-t)) • (A*D + C*B - B*C - D*A) := by
    intro t
    ext i j
    have h1 := congrFun (congrFun hAB i) j
    have h2 := congrFun (congrFun hCD i) j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] at * <;>
      have h1' := congrArg (fun x : ℝ => (1-t)^2*x) h1 <;>
      have h2' := congrArg (fun x : ℝ => t^2*x) h2 <;> nlinarith
  constructor
  · intro hall
    have he := hfactor (1/2)
    rw [hall] at he
    have hz : A*D + C*B - B*C - D*A = 0 := by
      norm_num at he
      exact (smul_eq_zero.mp he.symm).resolve_left (by norm_num)
    ext i j
    have hi := congrFun (congrFun hz i) j
    simp at hi ⊢
    linarith
  · intro hc t
    have hz : A*D + C*B - B*C - D*A = 0 := by
      ext i j
      have hi := congrFun (congrFun hc i) j
      simp at hi ⊢
      linarith
    have he := hfactor t
    rw [hz, smul_zero] at he
    exact sub_eq_zero.mp he