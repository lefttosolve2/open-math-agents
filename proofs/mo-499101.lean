import OMAStatements.S_mo_499101
import Mathlib

-- Problem: mo-499101
-- Upstream: https://mathoverflow.net/questions/499101
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_499101

open OMA.S_mo_499101

variable {R : Type*} [CommRing R]

theorem minor_eq (i : Fin 4) (k : Fin 3) : minorIdx i k = i.succAbove k := by
  fin_cases i <;> fin_cases k <;> decide

theorem cof_eq (M : Fin 4 → Fin 4 → R) (i j : Fin 4) :
    cofactor4 M i j =
      (-1 : R) ^ (i.val + j.val) * ((Matrix.of M).submatrix i.succAbove j.succAbove).det := by
  simp only [cofactor4, minor_eq, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    det3]
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [Fin.ext_iff]
    ring

theorem det_eq (M : Fin 4 → Fin 4 → R) :
    det4 M = (Matrix.of M).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [det4, cof_eq, Fin.sum_univ_four, Matrix.of_apply, Fin.succAbove_zero,
    Fin.val_zero, zero_add]
  ring

theorem mul_eq (A B : Fin 4 → Fin 4 → R) :
    Matrix.of (mul4 A B) = Matrix.of A * Matrix.of B := by
  ext i j
  simp only [Matrix.of_apply, mul4, Matrix.mul_apply, Fin.sum_univ_four]

theorem adj_eq (M : Fin 4 → Fin 4 → R) :
    Matrix.of (adj4 M) = (Matrix.of M).adjugate := by
  ext i j
  rw [Matrix.of_apply, adj4, cof_eq, Matrix.adjugate_fin_succ_eq_det_submatrix]

theorem adj_mul (M : Fin 4 → Fin 4 → R) (i j : Fin 4) :
    mul4 M (adj4 M) i j = if i = j then det4 M else 0 := by
  have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) R => A i j)
    (Matrix.mul_adjugate (Matrix.of M))
  rw [← adj_eq, ← mul_eq] at h
  simpa [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, det_eq, mul_ite] using h

theorem trace_eq (M : Fin 4 → Fin 4 → R) (h : ∀ i j, M i j = M j i) :
    entrywiseSum4 M (adj4 M) = 4 * det4 M := by
  have hh (i : Fin 4) : mul4 (adj4 M) M i i = det4 M := by
    have hh' := congrArg (fun A : Matrix (Fin 4) (Fin 4) R => A i i)
      (Matrix.adjugate_mul (Matrix.of M))
    rw [← adj_eq, ← mul_eq] at hh'
    simpa [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, det_eq] using hh'
  have h' (i : Fin 4) :
      M i 0 * adj4 M i 0 + M i 1 * adj4 M i 1 +
      M i 2 * adj4 M i 2 + M i 3 * adj4 M i 3 = det4 M := by
    have hi := hh i
    unfold mul4 at hi
    rw [← h i 0, ← h i 1, ← h i 2, ← h i 3] at hi
    convert hi using 1
    ring
  unfold entrywiseSum4
  rw [h' 0, h' 1, h' 2, h' 3]
  ring

theorem det_exp (M : Fin 4 → Fin 4 → R) :
    det4 M =
    M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) +
    M 0 1 * (-(M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0))) +
    M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) +
    M 0 3 * (-(M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0))) := by
  rfl

theorem hess_aux (w : Fin 5 → R) :
    det4 (fun i j => if i = j then 6 * (w i.castSucc + w 4) else 6 * w 4) =
      1296 * (w 1 * w 2 * w 3 * w 4 + w 0 * w 2 * w 3 * w 4 + w 0 * w 1 * w 3 * w 4 +
        w 0 * w 1 * w 2 * w 4 + w 0 * w 1 * w 2 * w 3) := by
  rw [det_exp]
  change (6 * (w 0 + w 4)) * ((6 * (w 1 + w 4)) * ((6 * (w 2 + w 4)) * (6 * (w 3 + w 4)) - (6 * w 4) * (6 * w 4)) - (6 * w 4) * ((6 * w 4) * (6 * (w 3 + w 4)) - (6 * w 4) * (6 * w 4)) + (6 * w 4) * ((6 * w 4) * (6 * w 4) - (6 * (w 2 + w 4)) * (6 * w 4))) +
    (6 * w 4) * (-((6 * w 4) * ((6 * (w 2 + w 4)) * (6 * (w 3 + w 4)) - (6 * w 4) * (6 * w 4)) - (6 * w 4) * ((6 * w 4) * (6 * (w 3 + w 4)) - (6 * w 4) * (6 * w 4)) + (6 * w 4) * ((6 * w 4) * (6 * w 4) - (6 * (w 2 + w 4)) * (6 * w 4)))) +
    (6 * w 4) * ((6 * w 4) * ((6 * w 4) * (6 * (w 3 + w 4)) - (6 * w 4) * (6 * w 4)) - (6 * (w 1 + w 4)) * ((6 * w 4) * (6 * (w 3 + w 4)) - (6 * w 4) * (6 * w 4)) + (6 * w 4) * ((6 * w 4) * (6 * w 4) - (6 * w 4) * (6 * w 4))) +
    (6 * w 4) * (-((6 * w 4) * ((6 * w 4) * (6 * w 4) - (6 * (w 2 + w 4)) * (6 * w 4)) - (6 * (w 1 + w 4)) * ((6 * w 4) * (6 * w 4) - (6 * (w 2 + w 4)) * (6 * w 4)) + (6 * w 4) * ((6 * w 4) * (6 * w 4) - (6 * w 4) * (6 * w 4)))) = _
  ring

theorem hess_eq (lam : Fin 5 → R) (x : Fin 4 → R) :
    det4 (sylvesterHessian lam x) = sylvesterHessianPoly lam x := by
  convert hess_aux (fun k => lam k * pentaForm x k) using 2
  · funext i j
    have hi : pentaForm x i.castSucc = x i := by fin_cases i <;> rfl
    simp only [sylvesterHessian, hi]
  · rfl

theorem hess_symm (lam : Fin 5 → R) (x : Fin 4 → R) (i j : Fin 4) :
    sylvesterHessian lam x i j = sylvesterHessian lam x j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [sylvesterHessian, h, Ne.symm h]

theorem edge (lam : Fin 5 → R) (x : Fin 4 → R) (p q : Fin 5) (hpq : p < q)
    (hp : pentaForm x p = 0) (hq : pentaForm x q = 0) :
    det4 (sylvesterHessian lam x) = 0 := by
  rw [hess_eq]
  fin_cases p <;> fin_cases q
  all_goals simp [Fin.lt_def] at hpq
  all_goals simp only [Fin.reduceFinMk] at hp hq
  all_goals simp [sylvesterHessianPoly, hp, hq]

theorem node (lam : Fin 5 → R) (x : Fin 4 → R) (p q r : Fin 5) (hpq : p < q)
    (hqr : q < r) (hp : pentaForm x p = 0) (hq : pentaForm x q = 0)
    (hr : pentaForm x r = 0) (i : Fin 4) :
    hessianGrad lam x i = 0 := by
  fin_cases p <;> fin_cases q
  all_goals simp [Fin.lt_def] at hpq
  all_goals fin_cases r
  all_goals simp [Fin.lt_def] at hqr
  all_goals fin_cases i
  all_goals simp only [Fin.reduceFinMk] at hp hq hr
  all_goals simp [hessianGrad, hp, hq, hr]

theorem covariant (P A : Fin 4 → Fin 4 → R) :
    det4 (mul4 (transpose4 P) (mul4 A P)) = (det4 P)^2 * det4 A := by
  have ht : Matrix.of (transpose4 P) = (Matrix.of P).transpose := rfl
  rw [det_eq, mul_eq, mul_eq, ht, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul,
    det_eq, det_eq]
  ring

theorem basis_eval {K : Type*} [Field K] (lam : Fin 5 → K) (i : Fin 4) :
    sylvesterCubic lam (stdBasis i) = lam i.castSucc - lam 4 := by
  fin_cases i
  · change sylvesterCubic lam (stdBasis 0) = lam 0 - lam 4
    norm_num [sylvesterCubic, pentaForm, stdBasis, Fin.ext_iff, sub_eq_add_neg]
  · change sylvesterCubic lam (stdBasis 1) = lam 1 - lam 4
    norm_num [sylvesterCubic, pentaForm, stdBasis, Fin.ext_iff, sub_eq_add_neg]
  · change sylvesterCubic lam (stdBasis 2) = lam 2 - lam 4
    norm_num [sylvesterCubic, pentaForm, stdBasis, Fin.ext_iff, sub_eq_add_neg]
  · change sylvesterCubic lam (stdBasis 3) = lam 3 - lam 4
    norm_num [sylvesterCubic, pentaForm, stdBasis, Fin.ext_iff, sub_eq_add_neg]

theorem pair_eval {K : Type*} [Field K] (lam : Fin 5 → K) :
    sylvesterCubic lam (fun j => if j = 0 ∨ j = 1 then 1 else 0) =
      lam 0 + lam 1 - 8 * lam 4 := by
  norm_num [sylvesterCubic, pentaForm, Fin.ext_iff]
  ring

theorem recover_eq {K : Type*} [Field K] (h6 : (6 : K) ≠ 0) (lam : Fin 5 → K) (k : Fin 5) :
    recoverLam (sylvesterCubic lam) k = lam k := by
  have h : (sylvesterCubic lam (stdBasis 0) + sylvesterCubic lam (stdBasis 1) -
      sylvesterCubic lam (fun j => if j = 0 ∨ j = 1 then 1 else 0)) / 6 = lam 4 := by
    rw [basis_eval, basis_eval, pair_eval]
    change (lam 0 - lam 4 + (lam 1 - lam 4) - (lam 0 + lam 1 - 8 * lam 4)) / 6 = _
    apply (div_eq_iff h6).2
    ring
  have h' (i : Fin 4) :
      sylvesterCubic lam (stdBasis i) +
      (sylvesterCubic lam (stdBasis 0) + sylvesterCubic lam (stdBasis 1) -
        sylvesterCubic lam (fun j => if j = 0 ∨ j = 1 then 1 else 0)) / 6 =
        lam i.castSucc := by
    rw [h, basis_eval]
    ring
  fin_cases k
  · exact h' 0
  · exact h' 1
  · exact h' 2
  · exact h' 3
  · exact h


theorem quintic_eq (u : Fin 5 → R) (t : R) :
    quinticResolvent u t = (t - u 0) * (t - u 1) * (t - u 2) * (t - u 3) * (t - u 4) := by
  unfold quinticResolvent
  ring

theorem quintic_root (u : Fin 5 → R) (k : Fin 5) : quinticResolvent u (u k) = 0 := by
  rw [quintic_eq]
  fin_cases k <;> simp

theorem quintic_swap (u : Fin 5 → R) (t : R) (a b : Fin 5) :
    quinticResolvent (fun k => if k = a then u b else if k = b then u a else u k) t =
      quinticResolvent u t := by
  have hp (v : Fin 5 → R) : quinticResolvent v t = ∏ k, (t - v k) := by
    rw [quintic_eq, Fin.prod_univ_five]
  rw [hp, hp]
  have hs (k : Fin 5) : (if k = a then u b else if k = b then u a else u k) =
      u ((Equiv.swap a b) k) := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> rfl
  simp_rw [hs]
  exact Equiv.prod_comp (Equiv.swap a b) (fun k => t - u k)

end OMA.Aux_mo_499101

open OMA.S_mo_499101 OMA.Aux_mo_499101 in
theorem OMA.solution : type_of% @OMA.S_mo_499101.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ lam x
    exact ⟨hess_eq lam x, adj_mul _, trace_eq _ (hess_symm lam x)⟩
  · intro R _ lam x
    refine ⟨edge lam x, ?_⟩
    intro p q r hpq hqr hp hq hr
    exact ⟨edge lam x p q hpq hp hq, node lam x p q r hpq hqr hp hq hr⟩
  · intro R _ P lam y
    refine ⟨?_, covariant P _⟩
    change applyMat4 P y 0 + applyMat4 P y 1 + applyMat4 P y 2 + applyMat4 P y 3 +
      -(applyMat4 P y 0 + applyMat4 P y 1 + applyMat4 P y 2 + applyMat4 P y 3) = 0
    exact add_neg_cancel _
  · intro K _ h6 lam mu
    refine ⟨recover_eq h6 lam, ?_⟩
    intro h k
    have he : sylvesterCubic lam = sylvesterCubic mu := funext h
    rw [← recover_eq h6 lam k, ← recover_eq h6 mu k, he]
  · intro R _ lam x t
    dsimp only
    exact ⟨quintic_eq _ _, quintic_root _, rfl, quintic_swap _ _⟩
