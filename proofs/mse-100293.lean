import OMAStatements.S_mse_100293
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_100293.main := by
  intro n hn
  have h3n : (0:ℤ) < 3*n := by omega
  have h2n : (0:ℤ) < 2*n := by omega
  constructor
  · intro x y
    unfold OMA.S_mse_100293.inRectangle OMA.S_mse_100293.inL
    omega
  · intro x y
    unfold OMA.S_mse_100293.inRectangle
    refine ⟨(x / (3*n), y / (2*n)), ?_, ?_⟩
    · have a1 := Int.emod_nonneg x (ne_of_gt h3n)
      have a2 := Int.emod_lt_of_pos x h3n
      have b1 := Int.emod_nonneg y (ne_of_gt h2n)
      have b2 := Int.emod_lt_of_pos y h2n
      have e1 := Int.emod_def x (3*n)
      have e2 := Int.emod_def y (2*n)
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨q1, q2⟩ ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      have e1 := ((Int.ediv_emod_unique h3n).mpr
        (⟨by ring, h1, h2⟩ : (x - 3*n*q1) + 3*n*q1 = x ∧ 0 ≤ x - 3*n*q1 ∧ x - 3*n*q1 < 3*n)).1
      have e2 := ((Int.ediv_emod_unique h2n).mpr
        (⟨by ring, h3, h4⟩ : (y - 2*n*q2) + 2*n*q2 = y ∧ 0 ≤ y - 2*n*q2 ∧ y - 2*n*q2 < 2*n)).1
      rw [← e1, ← e2]
