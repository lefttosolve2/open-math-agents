import OMAStatements.S_arxiv_2603_03055

open Polynomial
open scoped BigOperators
open OMA.S_arxiv_2603_03055

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_03055.main := by
  intro p _ hp5
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    have h2 : p ≠ 2 := by omega
    exact Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  set d : ℕ := (p - 1) / 2
  have hd_eq : p = 2 * d + 1 := by omega
  have hd2 : 2 ≤ d := by omega
  have hparam_deg : (parameter p).natDegree = 3 := by
    unfold parameter
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 3
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      omega
  have hhw_coeff : ∀ m, (legendreHW p).coeff m =
      if m < d + 1 then ((d.choose m : ℕ) : ZMod p) ^ 2 else 0 := by
    intro m
    unfold legendreHW
    dsimp only
    rw [Polynomial.finset_sum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_range, d]
  have hhw_deg : (legendreHW p).natDegree = d := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [hhw_coeff, if_neg (by omega)]
    · rw [hhw_coeff, if_pos (by omega), Nat.choose_self]
      simp
  have hcomp_deg : ((legendreHW p).comp (parameter p)).natDegree = d * 3 := by
    rw [Polynomial.natDegree_comp, hhw_deg, hparam_deg]
  have htrunc_le : (truncatedPeriod p).natDegree ≤ p - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    unfold truncatedPeriod
    rw [Polynomial.finset_sum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Polynomial.coeff_monomial, if_neg (by omega)]
  have hneg_le : (-truncatedPeriod p).natDegree ≤ p - 1 := by
    rw [Polynomial.natDegree_neg]
    exact htrunc_le
  constructor
  · intro heq
    have hdeg : ((legendreHW p).comp (parameter p)).natDegree = (truncatedPeriod p).natDegree :=
      congrArg Polynomial.natDegree heq
    omega
  · intro heq
    have hdeg : ((legendreHW p).comp (parameter p)).natDegree = (-truncatedPeriod p).natDegree :=
      congrArg Polynomial.natDegree heq
    omega
