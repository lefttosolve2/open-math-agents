import OMAStatements.S_arxiv_2409_02024
import Mathlib

open OMA.S_arxiv_2409_02024
open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02024.main := by
  intro R _ n x
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  set p : R[X] := ∏ j, (X - C (x j)) with hp
  have hmonic : p.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (x j)
  have hdeg : p.natDegree = n + 1 := by
    rw [hp, natDegree_finsetProd_X_sub_C_eq_card]; simp
  have hroot : ∀ j, p.eval (x j) = 0 := by
    intro j
    rw [hp, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hpow : ∀ j, x j ^ (n + 1) = ∑ k : Fin (n + 1), (-p.coeff k) * x j ^ (k : ℕ) := by
    intro j
    have h := hroot j
    rw [hmonic.as_sum, hdeg] at h
    simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at h
    rw [Fin.sum_univ_eq_sum_range (fun k => (-p.coeff k) * x j ^ k) (n + 1)]
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination h
  set V : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j => x j ^ (i : ℕ) with hV
  have hM : (Matrix.of fun i j : Fin (n + 1) =>
      x j ^ (if i = Fin.last n then n + 1 else (i : ℕ))) =
      V.updateRow (Fin.last n) (∑ k : Fin (n + 1), (-p.coeff k) • V k) := by
    ext i j
    by_cases hi : i = Fin.last n
    · subst hi
      simp [hpow j, hV, Finset.sum_apply]
    · simp [hi, hV, Matrix.updateRow_ne]
  rw [hM, Matrix.det_updateRow_sum]
  have hc : -p.coeff ((Fin.last n : Fin (n + 1)) : ℕ) = ∑ j, x j := by
    have h := prod_X_sub_C_nextCoeff (s := Finset.univ) x
    rw [← hp, nextCoeff_of_natDegree_pos (by omega), hdeg] at h
    simp only [Fin.val_last]
    simpa using congrArg Neg.neg h
  rw [hc, smul_eq_mul]
