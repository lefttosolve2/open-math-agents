import OMAStatements.S_arxiv_2406_18855
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_18855.main := by
  intro n c a ρ
  constructor
  · congr 1
    apply Finset.sum_congr rfl
    intro σ _
    simp only [ρ]
    rw [← Real.exp_sum]
    congr 1
    have h : ∑ i : Fin n, a (OMA.S_arxiv_2406_18855.grid (σ i)) =
        ∑ i : Fin n, a (OMA.S_arxiv_2406_18855.grid i) :=
      Equiv.sum_comp σ (fun i => a (OMA.S_arxiv_2406_18855.grid i))
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h]
    ring
  · simp only [OMA.S_arxiv_2406_18855.partition]
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Real.exp_add]
    congr 1
    ring
