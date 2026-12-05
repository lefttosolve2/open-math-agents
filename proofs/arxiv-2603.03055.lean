import OMAStatements.S_arxiv_2603_03055
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_03055.main := by
  intro p hp h5
  have hL : (p - 1) / 2 ≤ (OMA.S_arxiv_2603_03055.legendreHW p).natDegree := by
    apply le_natDegree_of_ne_zero
    simp only [OMA.S_arxiv_2603_03055.legendreHW, finset_sum_coeff, coeff_monomial]
    simp
  have hT : (OMA.S_arxiv_2603_03055.truncatedPeriod p).natDegree ≤ p - 1 := by
    unfold OMA.S_arxiv_2603_03055.truncatedPeriod
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.1 hj; omega)
  have hP : (OMA.S_arxiv_2603_03055.parameter p).natDegree = 3 := by
    unfold OMA.S_arxiv_2603_03055.parameter
    rw [natDegree_add_eq_right_of_natDegree_lt] <;> simp
  have hC : ((OMA.S_arxiv_2603_03055.legendreHW p).comp
      (OMA.S_arxiv_2603_03055.parameter p)).natDegree =
      (OMA.S_arxiv_2603_03055.legendreHW p).natDegree * 3 := by
    rw [natDegree_comp, hP]
  constructor
  · intro h
    rw [h] at hC
    omega
  · intro h
    rw [h, natDegree_neg] at hC
    omega
