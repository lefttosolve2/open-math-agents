import Mathlib

/-!
# The series of e^(in) diverges

The question asks whether `∑_{n ≥ 0} e^{in}` converges.
Formalized here: the series is not summable.

Source: https://math.stackexchange.com/questions/4863654
-/

namespace OMA.S_mse_4863654

theorem main : ¬ Summable (fun n : ℕ => Complex.exp (Complex.I * n)) := by
  sorry

end OMA.S_mse_4863654
