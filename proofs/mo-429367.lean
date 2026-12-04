import OMAStatements.S_mo_429367

-- Problem: Jacobi formula for matrices: variations
-- Upstream: formal-conjectures statements/mo-429367.lean:0 (declaration OMA.S_mo_429367.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target.

open Polynomial in
theorem OMA.detDerivAux (n : ℕ) (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (F' : Matrix (Fin n) (Fin n) ℝ) (x : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => F s i j) (F' i j) x) :
    HasDerivAt (fun s => (F s).det)
      (∑ σ : Equiv.Perm (Fin n), (((Equiv.Perm.sign σ : ℤ) : ℝ)) *
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, F x (σ j) j) • F' (σ i) i) x := by
  have h1 : (fun s => (F s).det) = fun s => ∑ σ : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign σ : ℤ) : ℝ)) * ∏ i : Fin n, F s (σ i) i := by
    funext s
    exact Matrix.det_apply' (F s)
  rw [h1]
  refine HasDerivAt.fun_sum (fun σ _ => ?_)
  refine HasDerivAt.const_mul _ ?_
  exact HasDerivAt.fun_finsetProd (fun i _ => h (σ i) i)

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro n A B t h
  refine ⟨((X : ℝ[X]) • B.map C + (A t).map C).det, ?_, ?_, ?_, ?_⟩
  · intro u
    have e := RingHom.map_det (Polynomial.evalRingHom u) ((X : ℝ[X]) • B.map C + (A t).map C)
    rw [Polynomial.coe_evalRingHom] at e
    rw [e]
    congr 1
    ext i j
    simp [add_comm]
    exact mul_comm _ _
  · exact Polynomial.coeff_det_X_add_C_zero B (A t)
  · set P : ℝ[X] := ((X : ℝ[X]) • B.map C + (A t).map C).det with hP
    have hev : ∀ u : ℝ, P.eval u = (A t + u • B).det := by
      intro u
      have e := RingHom.map_det (Polynomial.evalRingHom u) ((X : ℝ[X]) • B.map C + (A t).map C)
      rw [Polynomial.coe_evalRingHom] at e
      rw [hP, e]
      congr 1
      ext i j
      simp [add_comm]
      exact mul_comm _ _
    have hG : ∀ i j, HasDerivAt (fun u : ℝ => (A t + u • B) i j) (B i j) 0 := by
      intro i j
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (B i j)).const_add (A t i j)
      simpa using this
    have d1 := OMA.detDerivAux n (fun u => A t + u • B) B 0 hG
    have d2 := OMA.detDerivAux n A B t h
    have d3 : HasDerivAt (fun u => P.eval u) (P.derivative.eval 0) 0 := P.hasDerivAt 0
    have hfun : (fun u => P.eval u) = fun u => (A t + u • B).det := funext hev
    rw [hfun] at d3
    have e1 := d3.unique d1
    simp only [zero_smul, add_zero] at e1
    have e2 : P.coeff 1 = P.derivative.eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp
    rw [e2, e1, d2.deriv]
  · have := Polynomial.coeff_det_X_add_C_card B (A t)
    simpa using this
