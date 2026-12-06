import OMAStatements.S_oeis_a217976
import Mathlib

open OMA.S_oeis_a217976 Real

theorem OMA.solution : type_of% @OMA.S_oeis_a217976.main := by
  intro n i j _ _ hi hj
  simp only [A217865, A050504] at hi hj
  by_contra h
  have mono : Monotone fun k : ℕ => ((k : ℝ) + 1) * log ((k : ℝ) + 1) - k * log k := by
    refine monotone_nat_of_le_succ fun k => ?_
    have := convexOn_mul_log.2 (Set.mem_Ici.2 (Nat.cast_nonneg k))
      (Set.mem_Ici.2 (by positivity : (0 : ℝ) ≤ k + 2)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, show (1 / 2 : ℝ) * k + 1 / 2 * (k + 2) = k + 1 by ring] at this
    push_cast
    rw [add_assoc (k : ℝ) 1 1, one_add_one_eq_two]
    linarith
  have := mono (not_lt.1 h)
  have k (a b : ℝ) (m : ℤ) (e : ⌊a⌋ - ⌊b⌋ = m) : (m : ℝ) - 1 < a - b ∧ a - b < m + 1 := by
    subst e; push_cast; constructor <;>
      linarith [Int.floor_le a, Int.lt_floor_add_one a, Int.floor_le b, Int.lt_floor_add_one b]
  have := k _ _ _ hi
  have := k _ _ _ hj
  push_cast at *
  linarith
