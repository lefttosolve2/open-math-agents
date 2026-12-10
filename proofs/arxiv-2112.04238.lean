import OMAStatements.S_arxiv_2112_04238
import Mathlib

open Finset MvPolynomial

theorem OMA.key (n m : ℕ) (hm : 1 ≤ m) (i : Fin n) :
    X i * OMA.S_arxiv_2112_04238.elementary (univ.erase i) (m - 1) =
      ∑ T ∈ (univ.powersetCard m).filter (fun T => i ∈ T),
        ∏ j ∈ T, (X j : MvPolynomial (Fin n) ℚ) := by
  unfold OMA.S_arxiv_2112_04238.elementary
  rw [Finset.mul_sum]
  apply Finset.sum_nbij' (fun t => insert i t) (fun T => T.erase i)
  · grind
  · grind
  · grind
  · grind
  · grind

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04238.main := by
  intro n m _ hm
  simp_rw [OMA.key n m hm]
  unfold OMA.S_arxiv_2112_04238.elementary
  rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := univ.powersetCard m) (s' := fun T => T)]
  · apply Finset.sum_congr rfl
    intro T hT
    rw [mem_powersetCard] at hT
    simp_all
  · grind
