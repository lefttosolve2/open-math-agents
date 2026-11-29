import OMAStatements.S_mo_271471
import Mathlib

/-!
Disproof: the proposed maximizer fails for `n = 4`, `d = 1/6`.

At the centered point `p = (1 - d)/2 = 5/12` the threshold is `t = 2` and the score is `425/384`.
At `p = 2/3` (admissible, as `2/3 < 1 - d = 5/6`) the threshold is `t = 3` and the score is
`P(Bin(4, 2/3) ≥ 3) + P(Bin(4, 5/6) ≤ 3) = 48/81 + 671/1296 = 1439/1296 > 425/384`.
-/

namespace OMA.MO271471Disproof

open OMA.S_mo_271471

theorem c40 : Nat.choose 4 0 = 1 := by decide
theorem c41 : Nat.choose 4 1 = 4 := by decide
theorem c42 : Nat.choose 4 2 = 6 := by decide
theorem c43 : Nat.choose 4 3 = 4 := by decide
theorem c44 : Nat.choose 4 4 = 1 := by decide

theorem s1 : score 4 (2 / 3) (1 / 6) = 1439 / 1296 := by
  simp only [score, mass, Finset.sum_range_succ, Finset.sum_range_zero, c40, c41, c42, c43, c44]
  norm_num

theorem s2 : score 4 ((1 - 1 / 6) / 2) (1 / 6) = 425 / 384 := by
  simp only [score, mass, Finset.sum_range_succ, Finset.sum_range_zero, c40, c41, c42, c43, c44]
  norm_num

theorem disproof_main : ¬ (∀ n : ℕ, Even n → ∀ d : ℝ, 0 < d → d < 1 →
    ∀ p : ℝ, 0 < p → p < 1-d → score n p d ≤ score n ((1-d)/2) d) := by
  intro h
  have := h 4 (by decide) (1 / 6) (by norm_num) (by norm_num) (2 / 3) (by norm_num) (by norm_num)
  rw [s1, s2] at this
  norm_num at this

end OMA.MO271471Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271471.main) := OMA.MO271471Disproof.disproof_main
