import OMAStatements.S_arxiv_2409_02024
import Mathlib
open Finset Polynomial Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02024.main := by
  intro R _ n x
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  have hmonic : (∏ j : Fin (n + 1), (X - C (x j))).Monic :=
    monic_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (x i))
  have hdeg : (∏ j : Fin (n + 1), (X - C (x j))).natDegree = n + 1 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card]
    simp
  have hroot : ∀ j, (∏ j : Fin (n + 1), (X - C (x j))).eval (x j) = 0 := by
    intro j
    rw [eval_prod]
    exact prod_eq_zero (mem_univ j) (by simp)
  have hcoeff : (∏ j : Fin (n + 1), (X - C (x j))).coeff n = -∑ j, x j := by
    have h := prod_X_sub_C_coeff_card_pred (univ : Finset (Fin (n + 1))) x
      (by simp)
    simpa using h
  have has := hmonic.as_sum
  rw [hdeg] at has
  have hpow : ∀ j, x j ^ (n + 1) = ∑ k : Fin (n + 1),
      (-((∏ j : Fin (n + 1), (X - C (x j))).coeff (k : ℕ))) * x j ^ (k : ℕ) := by
    intro j
    have h1 : (X ^ (n + 1) + ∑ i ∈ range (n + 1),
        C ((∏ j : Fin (n + 1), (X - C (x j))).coeff i)
          * X ^ i).eval (x j) = 0 := by
      rw [← has]
      exact hroot j
    simp only [eval_add, eval_pow, eval_X,
      eval_finsetSum, eval_mul, eval_C] at h1
    have e := Fin.sum_univ_eq_sum_range
      (fun k ↦ (-((∏ j : Fin (n + 1), (X - C (x j))).coeff k)) * x j ^ k)
      (n + 1)
    refine Eq.trans ?_ e.symm
    simp only [neg_mul, sum_neg_distrib]
    linear_combination h1
  have key : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
      M = (of fun i j : Fin (n + 1) ↦ x j ^ (i : ℕ)).updateRow (Fin.last n)
        (∑ k : Fin (n + 1),
          (-((∏ j : Fin (n + 1), (X - C (x j))).coeff (k : ℕ)))
            • (of fun i j : Fin (n + 1) ↦ x j ^ (i : ℕ)) k) →
      M.det = (∑ j, x j) * (of fun i j : Fin (n + 1) ↦ x j ^ (i : ℕ)).det := by
    intro M hM
    rw [hM, det_updateRow_sum, Fin.val_last, hcoeff, neg_neg, smul_eq_mul]
  refine key _ ?_
  ext i j
  rw [updateRow_apply]
  by_cases hi : i = Fin.last n
  · rw [if_pos hi]
    simp only [of_apply, if_pos hi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hpow j
  · rw [if_neg hi]
    simp only [of_apply, if_neg hi]
