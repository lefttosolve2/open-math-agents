import OMAStatements.S_mo_334657
import Mathlib.Tactic

/-!
# Proof of critical-value and branch-point evaluation for `P = (X^5 - X)^4` (`mo-334657`)

Since `P' = 4 * (X^5 - X)^3 * (5 * X^4 - 1)`, a complex number `c` satisfies `P'(c) = 0`
iff `c^5 - c = 0` (giving `P(c) = 0`) or `5 * c^4 - 1 = 0` (giving
`P(c) = (c * (c^4 - 1))^4 = c^4 * (-4/5)^4 = 256 / 3125`).
Moreover, if `x^5 - x - 1 = 0` then `x^5 - x = 1`, so `P(x) = 1`.
-/

namespace OMA.P_mo_334657

open Polynomial
open OMA.S_mo_334657

private lemma deriv_P :
    derivative P = 4 * (X ^ 5 - X) ^ 3 * (5 * X ^ 4 - 1) := by
  dsimp [P]
  rw [derivative_pow, derivative_sub, derivative_X_pow, derivative_X]
  simp only [Nat.cast_ofNat, map_ofNat]

private lemma solve_main :
    {v : ℂ | ∃ c : ℂ, (derivative P).eval c = 0 ∧ P.eval c = v} = {0, 256 / 3125} ∧
      ∀ x : ℂ, x ^ 5 - x - 1 = 0 → P.eval x = 1 := by
  constructor
  · ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [deriv_P] at hc
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_ofNat, eval_one] at hc
      have hmul : (c ^ 5 - c) = 0 ∨ 5 * c ^ 4 - 1 = 0 := by
        rcases mul_eq_zero.mp hc with h1 | h2
        · rcases mul_eq_zero.mp h1 with h4 | h3
          · norm_num at h4
          · exact Or.inl (eq_zero_of_pow_eq_zero h3)
        · exact Or.inr h2
      dsimp [P]
      simp only [eval_pow, eval_sub, eval_X]
      rcases hmul with h0 | h5
      · left
        rw [h0]
        ring
      · right
        have hc4 : c ^ 4 = 1 / 5 := by linear_combination h5 / 5
        calc
          (c ^ 5 - c) ^ 4 = (c * (c ^ 4 - 1)) ^ 4 := by ring
          _ = c ^ 4 * (c ^ 4 - 1) ^ 4 := by ring
          _ = (1 / 5) * (1 / 5 - 1) ^ 4 := by rw [hc4]
          _ = 256 / 3125 := by norm_num
    · rintro (rfl | rfl)
      · refine ⟨0, ?_, ?_⟩
        · rw [deriv_P]
          simp
        · dsimp [P]
          simp
      · let r : ℝ := Real.sqrt (Real.sqrt (1 / 5 : ℝ))
        have hr2 : r ^ 2 = Real.sqrt (1 / 5 : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
        have hr4 : r ^ 4 = (1 / 5 : ℝ) := by
          calc
            r ^ 4 = (r ^ 2) ^ 2 := by ring
            _ = (Real.sqrt (1 / 5 : ℝ)) ^ 2 := by rw [hr2]
            _ = 1 / 5 := Real.sq_sqrt (by norm_num)
        have hc4 : (r : ℂ) ^ 4 = 1 / 5 := by
          calc
            (r : ℂ) ^ 4 = ((r ^ 4 : ℝ) : ℂ) := by push_cast; rfl
            _ = ((1 / 5 : ℝ) : ℂ) := by rw [hr4]
            _ = 1 / 5 := by push_cast; rfl
        refine ⟨(r : ℂ), ?_, ?_⟩
        · rw [deriv_P]
          simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_ofNat, eval_one]
          rw [hc4]
          norm_num
        · dsimp [P]
          simp only [eval_pow, eval_sub, eval_X]
          calc
            ((r : ℂ) ^ 5 - (r : ℂ)) ^ 4 = (r : ℂ) ^ 4 * ((r : ℂ) ^ 4 - 1) ^ 4 := by ring
            _ = (1 / 5) * (1 / 5 - 1) ^ 4 := by rw [hc4]
            _ = 256 / 3125 := by norm_num
  · intro x hx
    have hx1 : x ^ 5 - x = 1 := sub_eq_zero.mp hx
    dsimp [P]
    simp [hx1]

end OMA.P_mo_334657

theorem OMA.solution : type_of% @OMA.S_mo_334657.main :=
  OMA.P_mo_334657.solve_main
