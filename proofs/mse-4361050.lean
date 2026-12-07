import OMAStatements.S_mse_4361050
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4361050.main := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 3 + 3 * Real.sin x + 2 * Real.cos x) (3 * x ^ 2 + 3 * Real.cos x - 2 * Real.sin x) x := by
    intro x
    have := ((hasDerivAt_pow 3 x).add ((Real.hasDerivAt_sin x).const_mul 3)).add ((Real.hasDerivAt_cos x).const_mul 2)
    exact this.congr_deriv (by first | (norm_num; ring) | norm_num | (push_cast; ring))
  refine (strictMono_of_deriv_pos (fun x => ?_)).injective
  rw [(hd x).deriv]
  have h1 : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have h2 := Real.sin_le_one x
  nlinarith [sq_nonneg x]
