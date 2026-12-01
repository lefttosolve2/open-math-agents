import OMAStatements.S_mo_90824
import Mathlib

open OMA.S_mo_90824

private def unitSq : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1)]

theorem OMA.solution : type_of% @OMA.S_mo_90824.main := by
  unfold Phi4
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨unitSq, ?_, ?_⟩
    · simp [IsConvexQuad, cross, unitSq]
    · simp [maxTri, triArea, area4, cross, unitSq]
  · rintro r ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
    have harea : cross (p 0) (p 1) (p 2) + cross (p 2) (p 3) (p 0) = 2 * area4 p := by
      simp only [cross, area4]; ring
    have hpos : 0 < area4 p := by linarith
    have hm1 : triArea (p 0) (p 1) (p 2) ≤ maxTri p := by
      unfold maxTri; exact le_max_of_le_left (le_max_left _ _)
    have hm2 : triArea (p 0) (p 2) (p 3) ≤ maxTri p := by
      unfold maxTri; exact le_max_of_le_right (le_max_left _ _)
    have e1 : triArea (p 0) (p 1) (p 2) = cross (p 0) (p 1) (p 2) / 2 := by
      rw [triArea, abs_of_pos h1]
    have e2 : triArea (p 0) (p 2) (p 3) = cross (p 2) (p 3) (p 0) / 2 := by
      rw [triArea, show cross (p 0) (p 2) (p 3) = cross (p 2) (p 3) (p 0) by
        simp only [cross]; ring, abs_of_pos h3]
    rw [le_div_iff₀ hpos]
    linarith
