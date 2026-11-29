import OMAReductions.R_oeis_a351494_R1
import Mathlib

namespace A351494H1

theorem core (n : ℕ) (hn : 1 ≤ n) (hsq : ¬ IsSquare (n + 1)) (x : ℚ) :
    (n : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0 := by
  intro h
  apply hsq
  have h2 : ((n + 1 : ℕ) : ℚ) = ((n : ℚ) * x + 1) * ((n : ℚ) * x + 1) := by
    push_cast
    linear_combination (-(n : ℚ)) * h
  exact Rat.isSquare_natCast_iff.mp ⟨_, h2⟩

end A351494H1

theorem OMA.solution : OMA.R_oeis_a351494_R1.H1 :=
  fun n hn hsq x => A351494H1.core n hn hsq x
