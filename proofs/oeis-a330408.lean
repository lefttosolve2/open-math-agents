import OMAStatements.S_oeis_a330408
open OMA.S_oeis_a330408 Real
-- Golfed version of the original disproof: A(19,19) = 95 but b 19 = 19 * round (sqrt 19) = 76.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330408.main) := fun h => by
  have := h 19 (by norm_num)
  have : round √19 = 4 := by
    rw [round_eq, Int.floor_eq_iff]
    have := sq_sqrt (show (0:ℝ) ≤ 19 by norm_num)
    have := sqrt_nonneg 19
    constructor <;> push_cast <;> nlinarith
  simp_all [b, show A 19 19 = 95 by decide]
