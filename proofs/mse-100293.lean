import OMAStatements.S_mse_100293
import Mathlib

open OMA.S_mse_100293

theorem OMA.solution : type_of% @OMA.S_mse_100293.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [inRectangle, inL]
    constructor
    · intro h
      omega
    · intro h
      omega
  · intro x y
    have h3 : 0 < 3 * n := by omega
    have h2 : 0 < 2 * n := by omega
    refine ⟨(x / (3 * n), y / (2 * n)), ?_, ?_⟩
    · simp only [inRectangle]
      have e1 : x - 3 * n * (x / (3 * n)) = x % (3 * n) := by rw [Int.emod_def]
      have e2 : y - 2 * n * (y / (2 * n)) = y % (2 * n) := by rw [Int.emod_def]
      rw [e1, e2]
      exact ⟨Int.emod_nonneg _ h3.ne', Int.emod_lt_of_pos _ h3,
        Int.emod_nonneg _ h2.ne', Int.emod_lt_of_pos _ h2⟩
    · rintro ⟨q1, q2⟩ ⟨hx0, hx1, hy0, hy1⟩
      simp only at hx0 hx1 hy0 hy1
      have u1 : x / (3 * n) = q1 := ((Int.ediv_emod_unique h3).2
        (show (x - 3 * n * q1) + 3 * n * q1 = x ∧ 0 ≤ x - 3 * n * q1 ∧ x - 3 * n * q1 < 3 * n
          from ⟨by ring, hx0, hx1⟩)).1
      have u2 : y / (2 * n) = q2 := ((Int.ediv_emod_unique h2).2
        (show (y - 2 * n * q2) + 2 * n * q2 = y ∧ 0 ≤ y - 2 * n * q2 ∧ y - 2 * n * q2 < 2 * n
          from ⟨by ring, hy0, hy1⟩)).1
      simp only [Prod.mk.injEq]
      exact ⟨u1.symm, u2.symm⟩
