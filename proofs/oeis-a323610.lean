import OMAStatements.S_oeis_a323610
import Mathlib

open OMA.S_oeis_a323610

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a323610.main) := by
  intro h
  apply h.2 48 (by decide) (by decide)
  refine ⟨{1,2,7,10,11,12,13,14,16,17,21,22,27,28,32,33,35,36,37,38,39,42,47,48}, by decide, ?_⟩
  intro j hj
  interval_cases j <;> decide +kernel