import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R2.H3.R1.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R2.H3.R1
-- Credit: @synrize
-- H3 := ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 - p 1 = c) → Collinear ℝ S
--
-- A set of points with `p 0 - p 1 = c` lies on the line `{(c + t, t) : t : ℝ}`, i.e. on
-- `!₂[c, 0] + t • !₂[1, 1]`.  Hence it is contained in an affine line and is collinear.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1.H3 := by
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single 0 c,
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, ?_⟩
  intro p hp
  refine ⟨p 1, ?_⟩
  have h0 : p 0 = p 1 + c := by
    have h := hS p hp
    linarith
  ext i
  fin_cases i
  · simpa [EuclideanSpace.single_apply] using h0
  · simp [EuclideanSpace.single_apply]
