-- Adapted from lefttosolve2/open-math-agents#74006 (Apache-2.0); modified.
import OMAStatements.S_mo_308840

open OMA.S_mo_308840

private lemma eval_normPolynomial {n r p : ℕ} (hp : Even p)
    (L : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (x : Fin r → ℝ) :
    MvPolynomial.eval x (normPolynomial p L) = normPower p (L x) := by
  simp [normPolynomial, normPower, Matrix.toMvPolynomial_eval_eq_apply,
    LinearMap.toMatrix'_mulVec, hp.pow_abs]

theorem OMA.solution : type_of% @OMA.S_mo_308840.main := by
  intro n r s p X Y bX bY _ hp
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨bX.equivFun.symm.trans (U.trans bY.equivFun), ?_⟩
    apply MvPolynomial.funext
    intro x
    simpa [eval_normPolynomial hp] using hU (bX.equivFun.symm x)
  · rintro ⟨S, hS⟩
    refine ⟨bX.equivFun.trans (S.trans bY.equivFun.symm), ?_⟩
    intro x
    have h := congrArg (MvPolynomial.eval (bX.equivFun x)) hS
    simpa [eval_normPolynomial hp] using h
