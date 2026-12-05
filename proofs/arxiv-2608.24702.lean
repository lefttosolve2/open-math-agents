import OMAStatements.S_arxiv_2608_24702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_24702.main := by
  intro n k hn hk f hf x
  congr 1
  unfold OMA.S_arxiv_2608_24702.hilbertSchmidtSq
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin n)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rfl
