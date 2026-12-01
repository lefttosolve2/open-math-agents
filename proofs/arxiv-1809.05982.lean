import OMAStatements.S_arxiv_1809_05982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_05982.main := by
  intro R _ I l η t ht hη
  have e : (1 + t) ^ 2 - (1 + l - η) * (1 + t) + l = l * t ^ 2 := by
    rw [hη]
    ring
  refine ⟨e, ?_⟩
  rw [e, pow_two, pow_two]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ht ht)
