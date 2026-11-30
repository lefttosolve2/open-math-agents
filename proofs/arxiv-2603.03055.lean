import OMAStatements.S_arxiv_2603_03055

open Polynomial
open scoped BigOperators

namespace OMA.S_arxiv_2603_03055

private lemma degree_legendre (p : ℕ) [Fact p.Prime] :
    (legendreHW p).natDegree = (p - 1) / 2 := by
  let d := (p - 1) / 2
  unfold legendreHW
  change (∑ j ∈ Finset.range (d + 1),
    monomial j (((d.choose j : ℕ) : ZMod p)^2)).natDegree = d
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    calc
      _ ≤ j := natDegree_monomial_le _
      _ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  · apply le_natDegree_of_ne_zero
    rw [finsetSum_coeff]
    rw [Finset.sum_eq_single d]
    · simp
    · intro j _ hj
      simp [coeff_monomial, hj]
    · simp

private lemma degree_parameter (p : ℕ) [Fact p.Prime] : (parameter p).natDegree = 3 := by
  unfold parameter
  rw [natDegree_add_eq_right_of_natDegree_lt]
  · simp
  · simp

private lemma degree_cut (p : ℕ) [Fact p.Prime] : (truncatedPeriod p).natDegree ≤ p - 1 := by
  unfold truncatedPeriod
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_monomial_le _).trans
  have := Finset.mem_range.mp hj
  omega

private lemma counterexample (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (legendreHW p).comp (parameter p) ≠ truncatedPeriod p ∧
    (legendreHW p).comp (parameter p) ≠ -truncatedPeriod p := by
  have hl : p - 1 < ((legendreHW p).comp (parameter p)).natDegree := by
    rw [natDegree_comp, degree_legendre, degree_parameter]
    omega
  constructor <;> intro h <;> rw [h] at hl
  · exact (not_lt_of_ge (degree_cut p)) hl
  · rw [natDegree_neg] at hl
    exact (not_lt_of_ge (degree_cut p)) hl

end OMA.S_arxiv_2603_03055

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_03055.main := by
  exact OMA.S_arxiv_2603_03055.counterexample
