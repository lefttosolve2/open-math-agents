import OMAStatements.S_mo_90824
import Mathlib

/-!
The diagonal `p0 p2` splits a convex quadrilateral into the triangles `p0 p1 p2` and `p0 p2 p3`,
so its area is at most twice the largest vertex triangle: every ratio is at least `1/2`. The unit
square attains `1/2`.
-/

open OMA.S_mo_90824

private lemma lower (p : Fin 4 → ℝ × ℝ) (hp : IsConvexQuad p) : 1 / 2 ≤ maxTri p / area4 p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hc : cross (p 0) (p 2) (p 3) = cross (p 2) (p 3) (p 0) := by unfold cross; ring
  have harea : area4 p = triArea (p 0) (p 1) (p 2) + triArea (p 0) (p 2) (p 3) := by
    unfold triArea
    rw [abs_of_pos h1, hc, abs_of_pos h3]
    unfold area4 cross; ring
  have hpos : 0 < area4 p := by
    rw [harea]; unfold triArea; rw [hc]; positivity
  have ha : triArea (p 0) (p 1) (p 2) ≤ maxTri p := by
    unfold maxTri; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hb : triArea (p 0) (p 2) (p 3) ≤ maxTri p := by
    unfold maxTri; exact le_trans (le_max_left _ _) (le_max_right _ _)
  rw [le_div_iff₀ hpos]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_90824.main := by
  unfold Phi4
  apply IsLeast.csInf_eq
  refine ⟨⟨![(0, 0), (1, 0), (1, 1), (0, 1)], ?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cross]
  · simp [maxTri, triArea, cross, area4]
  · rintro r ⟨p, hp, rfl⟩
    exact lower p hp
