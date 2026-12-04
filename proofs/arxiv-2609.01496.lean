import OMAStatements.S_arxiv_2609_01496
import Mathlib

open OMA.S_arxiv_2609_01496

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_01496.main := by
  rintro k n _ labels ⟨s, hs⟩
  have h1 : Even (∑ i, ((labels i).val + (s ((finRotate n).symm i)).val + (s i).val)) :=
    Finset.even_sum _ (fun i _ => (hs i).2.2)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp (finRotate n).symm (fun i => (s i).val)] at h1
  have h2 : (∑ i, (labels i).val) + (∑ i, (s i).val) + (∑ i, (s i).val)
      = (∑ i, (labels i).val) + 2 * (∑ i, (s i).val) := by ring
  rw [h2] at h1
  exact (Nat.even_add.mp h1).mpr (even_two_mul _)
