import OMAStatements.S_mo_335193
import Mathlib

open OMA.S_mo_335193

theorem OMA.solution : type_of% @OMA.S_mo_335193.main := by
  intro V E _ _ _ src dst hloop _
  ext v w
  simp only [Matrix.mul_apply, Matrix.transpose_apply, orientedIncidence, degreeMatrix,
    symmetricAdjacency, Matrix.sub_apply]
  by_cases hvw : v = w
  · subst hvw
    simp only [if_true]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := hloop e
    split_ifs <;> simp_all
  · simp only [hvw, if_false, zero_sub]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := hloop e
    split_ifs <;> simp_all
