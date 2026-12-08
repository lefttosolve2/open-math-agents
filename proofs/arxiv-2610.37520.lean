import OMAStatements.S_arxiv_2610_37520
import Mathlib

-- Problem: arxiv-2610.37520
-- Upstream: https://arxiv.org/abs/2610.37520
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2610_37520 in
lemma OMA.Aux2610.hasDeriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt β (((6 * x ^ 2 - 8 * x + 2) * (x * (x ^ 3 - x ^ 2 + 2 * x + 2) ^ 2) -
      (2 * x ^ 3 - 4 * x ^ 2 + 2 * x + 1) *
        ((x ^ 3 - x ^ 2 + 2 * x + 2) ^ 2 +
          x * (2 * (x ^ 3 - x ^ 2 + 2 * x + 2) * (3 * x ^ 2 - 2 * x + 2)))) /
      (x * (x ^ 3 - x ^ 2 + 2 * x + 2) ^ 2) ^ 2) x := by
  have hp : 0 < x ^ 3 - x ^ 2 + 2 * x + 2 := by nlinarith [sq_nonneg (x - 1), sq_nonneg x]
  have h1 : HasDerivAt (fun s : ℝ => 2 * s ^ 3 - 4 * s ^ 2 + 2 * s + 1) (6 * x ^ 2 - 8 * x + 2) x := by
    have := ((((hasDerivAt_pow 3 x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul 4)).add
      ((hasDerivAt_id x).const_mul 2)).add_const 1
    convert this using 1 <;> first | rfl | ring
  have hP : HasDerivAt (fun s : ℝ => s ^ 3 - s ^ 2 + 2 * s + 2) (3 * x ^ 2 - 2 * x + 2) x := by
    have := (((hasDerivAt_pow 3 x).sub (hasDerivAt_pow 2 x)).add
      ((hasDerivAt_id x).const_mul 2)).add_const 2
    convert this using 1 <;> first | rfl | ring
  have h2 : HasDerivAt (fun s : ℝ => s * (s ^ 3 - s ^ 2 + 2 * s + 2) ^ 2)
      ((x ^ 3 - x ^ 2 + 2 * x + 2) ^ 2 +
        x * (2 * (x ^ 3 - x ^ 2 + 2 * x + 2) * (3 * x ^ 2 - 2 * x + 2))) x := by
    have := (hasDerivAt_id x).mul (hP.pow 2)
    convert this using 1 <;> first | rfl | (simp only [id, Pi.pow_apply]; push_cast; ring)
  exact h1.div h2 (by positivity)

open OMA.S_arxiv_2610_37520 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_37520.main := by
  refine ⟨?_, by unfold β; norm_num, by norm_num⟩
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
    exact (OMA.Aux2610.hasDeriv x hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans (by norm_num) hx
    rw [(OMA.Aux2610.hasDeriv x hx0).deriv]
    have hp : 0 < x ^ 3 - x ^ 2 + 2 * x + 2 := by nlinarith [sq_nonneg (x - 1), sq_nonneg x]
    apply div_neg_of_neg_of_pos _ (by positivity)
    have ht : 0 ≤ x - 27 / 20 := by linarith [hx.out]
    have hPi : x * (x ^ 3 - x ^ 2 + 2 * x + 2) * (6 * x ^ 2 - 8 * x + 2)
        - (x ^ 3 - x ^ 2 + 2 * x + 2) * (2 * x ^ 3 - 4 * x ^ 2 + 2 * x + 1)
        - 2 * x * (3 * x ^ 2 - 2 * x + 2) * (2 * x ^ 3 - 4 * x ^ 2 + 2 * x + 1) < 0 := by
      set t := x - 27 / 20 with htdef
      have hxt : x = t + 27 / 20 := by rw [htdef]; ring
      rw [hxt]
      nlinarith [pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6,
        sq_nonneg (t - 1 / 6)]
    have : (6 * x ^ 2 - 8 * x + 2) * (x * (x ^ 3 - x ^ 2 + 2 * x + 2) ^ 2) -
      (2 * x ^ 3 - 4 * x ^ 2 + 2 * x + 1) *
        ((x ^ 3 - x ^ 2 + 2 * x + 2) ^ 2 +
          x * (2 * (x ^ 3 - x ^ 2 + 2 * x + 2) * (3 * x ^ 2 - 2 * x + 2))) =
      (x ^ 3 - x ^ 2 + 2 * x + 2) * (x * (x ^ 3 - x ^ 2 + 2 * x + 2) * (6 * x ^ 2 - 8 * x + 2)
        - (x ^ 3 - x ^ 2 + 2 * x + 2) * (2 * x ^ 3 - 4 * x ^ 2 + 2 * x + 1)
        - 2 * x * (3 * x ^ 2 - 2 * x + 2) * (2 * x ^ 3 - 4 * x ^ 2 + 2 * x + 1)) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg hp hPi
