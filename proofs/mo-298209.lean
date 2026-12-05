import OMAStatements.S_mo_298209
import Mathlib

/-!
# Proof of MathOverflow 298209 (Strict concavity identity for quadratic payoff)

Proves `OMA.S_mo_298209.main`: for `F(x) = x * (t - x / 2)`, the Jensen gap equals
`w * (1 - w) * (a - b)^2 / 2`, which is strictly positive when `0 < w < 1` and `a ≠ b`.
-/

namespace OMA.P_mo_298209

private lemma main_proof :
    ∀ (t a b w : ℝ) (_ : 0 < w) (_ : w < 1) (_ : a ≠ b),
      let F : ℝ → ℝ := fun x => x * (t - x / 2)
      F (w * a + (1 - w) * b) - (w * F a + (1 - w) * F b) = w * (1 - w) * (a - b) ^ 2 / 2 ∧
      0 < F (w * a + (1 - w) * b) - (w * F a + (1 - w) * F b) := by
  intro t a b w hw hw' hab
  dsimp only
  have hid : (w * a + (1 - w) * b) * (t - (w * a + (1 - w) * b) / 2) -
      (w * (a * (t - a / 2)) + (1 - w) * (b * (t - b / 2))) =
      w * (1 - w) * (a - b) ^ 2 / 2 := by
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have h1w : 0 < 1 - w := sub_pos.2 hw'
  have hsq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hab)
  positivity

end OMA.P_mo_298209

/-- Affirmative proof of `OMA.S_mo_298209.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_298209.main := OMA.P_mo_298209.main_proof
