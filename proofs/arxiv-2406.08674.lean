import OMAStatements.S_arxiv_2406_08674
import Mathlib

open scoped BigOperators

lemma sum_internal_nat {V : Type*} [Fintype V] [DecidableEq V]
    (edges : Multiset (V × V)) :
    (∑ v, OMA.S_arxiv_2406_08674.internalDegree edges v) = 2 * edges.card := by
  induction edges using Multiset.induction_on with
  | empty => simp [OMA.S_arxiv_2406_08674.internalDegree]
  | @cons a s ih =>
    simp [OMA.S_arxiv_2406_08674.internalDegree]
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_08674.main := by
  intro V instF instD internalEdges externalDegree
  have hi : (∑ v, (OMA.S_arxiv_2406_08674.internalDegree internalEdges v : ℝ)) =
      2 * (internalEdges.card : ℝ) := by
    rw [← Nat.cast_sum]
    rw [sum_internal_nat]
    norm_num
  simp_rw [Nat.cast_add, mul_sub]
  simp only [Finset.sum_sub_distrib]
  have hab : (∑ x : V, (Real.pi / 3) *
      ((externalDegree x : ℝ) +
        (OMA.S_arxiv_2406_08674.internalDegree internalEdges x : ℝ))) =
      (∑ x : V, (Real.pi / 3) * (externalDegree x : ℝ)) +
      ∑ x : V, (Real.pi / 3) *
        (OMA.S_arxiv_2406_08674.internalDegree internalEdges x : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hab]
  have hc : (∑ _ : V, (6 : ℝ)) = 6 * (Fintype.card V : ℝ) := by
    norm_num [Finset.sum_const, nsmul_eq_mul]
    ring
  have he : (∑ v : V, (Real.pi / 3) * (externalDegree v : ℝ)) =
      (Real.pi / 3) * ∑ v : V, (externalDegree v : ℝ) := by
    rw [Finset.mul_sum]
  have hI : (∑ v : V, (Real.pi / 3) *
      (OMA.S_arxiv_2406_08674.internalDegree internalEdges v : ℝ)) =
      (Real.pi / 3) * ∑ v : V,
        (OMA.S_arxiv_2406_08674.internalDegree internalEdges v : ℝ) := by
    rw [Finset.mul_sum]
  have hc' : (∑ x : V, (Real.pi / 3) * (6 : ℝ)) =
      (Real.pi / 3) * (6 * (Fintype.card V : ℝ)) := by
    rw [← Finset.mul_sum, hc]
  rw [hc', he, hI, hi]
  ring
