import OMAStatements.S_arxiv_2409_02024
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02024.main := by
  intro R _ n x
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  set Q : Polynomial R := ∏ l : Fin (n + 1), (Polynomial.X - Polynomial.C (x l)) with hQ
  have hmon : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun l _ => Polynomial.monic_X_sub_C (x l))
  have hdeg : Q.natDegree = n + 1 := by
    rw [hQ, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
    simp
  have hcoef : Q.coeff n = -∑ j, x j := by
    have := Polynomial.prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (n + 1))) x
      (by simp)
    simpa using this
  have heval : ∀ j, x j ^ (n + 1) = ∑ k : Fin (n + 1), (-Q.coeff k) * x j ^ (k : ℕ) := by
    intro j
    have h0 : Q.eval (x j) = 0 := by
      rw [hQ, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have h1 := congrArg (Polynomial.eval (x j)) hmon.as_sum
    rw [h0, hdeg] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C] at h1
    rw [Fin.sum_univ_eq_sum_range (fun k => (-Q.coeff k) * x j ^ k) (n + 1)]
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination -h1
  set V : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j => x j ^ (i : ℕ) with hV
  have hM : (Matrix.of fun i j : Fin (n + 1) =>
      x j ^ (if i = Fin.last n then n + 1 else (i : ℕ))) =
      V.updateRow (Fin.last n) (∑ k : Fin (n + 1), (-Q.coeff (k : ℕ)) • V k) := by
    ext i j
    by_cases hi : i = Fin.last n
    · rw [hi, Matrix.updateRow_self]
      simp only [Matrix.of_apply, if_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hV]
      exact heval j
    · rw [Matrix.updateRow_ne hi]
      simp [hV, hi]
  rw [hM, Matrix.det_updateRow_sum]
  simp [Fin.val_last, hcoef, smul_eq_mul]
