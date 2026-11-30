import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R3.H3.R1.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R3.H3.R1
-- Credit: @zzzfu411

/-! Every point p with p 0 - p 1 = c equals p 1 times (1, 1) plus (c, 0). -/

namespace OMA.W9Triv3

/-- Points on a line `x - y = c` are collinear. -/
theorem coll (c : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2))) (h : ∀ p ∈ S, p 0 - p 1 = c) :
    Collinear ℝ S := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single 0 c, EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, ?_⟩
  intro p hp
  refine ⟨p 1, ?_⟩
  have hp' := h p hp
  ext i
  fin_cases i
  · simp [EuclideanSpace.single_apply]
    linarith
  · simp [EuclideanSpace.single_apply]

end OMA.W9Triv3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R1.H3 :=
  fun c S h => OMA.W9Triv3.coll c S h
