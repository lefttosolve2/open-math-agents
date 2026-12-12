import Mathlib

/-!
# The lines x − y = r partition the plane

The question asks: for each real `r` let `A_r = {(x, y) ∈ ℝ × ℝ : x − y = r}`; prove that `{A_r : r ∈ ℝ}` is a partition of `ℝ × ℝ`.
Formalized as: every `A_r` is nonempty, and every point of `ℝ × ℝ` lies in exactly one `A_r`.

Source: https://math.stackexchange.com/questions/1318579
-/

namespace OMA.S_mse_1318579

theorem main : (∀ r : ℝ, ({p : ℝ × ℝ | p.1 - p.2 = r}).Nonempty) ∧ ∀ p : ℝ × ℝ, ∃! r : ℝ, p ∈ {q : ℝ × ℝ | q.1 - q.2 = r} := by
  sorry

end OMA.S_mse_1318579
