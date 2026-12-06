import OMAStatements.S_mo_97080
import Mathlib

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_97080.main) := by
  intro h
  have := (h 2 !![1, 1; -3, -3] ⟨!![-1, 1; 1, -1], !![1, 0; -2, 1], ⟨?_, ?_⟩, ?_, ?_⟩).1 ![1, 0]
    (fun z hz => by
      have : z * (z + 2) = 0 := by simp [det_fin_two] at hz; linear_combination hz
      rcases mul_eq_zero.1 this with h | h
      · exact .inl h
      · exact .inr (by rw [eq_neg_of_add_eq_zero_left h]; norm_num)) ?_ 1 ?_
  · norm_num at this
  all_goals first
    | intro i j; fin_cases i <;> fin_cases j <;> simp
    | intro i; fin_cases i <;> simp [Fin.sum_univ_two]
    | ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> norm_num
    | simp [det_fin_two, vecMul, dotProduct, Fin.sum_univ_two]
