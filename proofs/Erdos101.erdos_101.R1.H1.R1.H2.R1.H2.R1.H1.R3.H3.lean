import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3
import Mathlib.Analysis.InnerProductSpace.PiL2

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H3
-- Credit: @BobAlex1234
-- A nonzero step from a toward a different point b does not stay at a.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro a b hab c hc h
  have h0 : c • (b - a) = 0 := by
    have := congrArg (fun x => x - a) h
    simpa [add_sub_cancel_left] using this
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab
  exact hba ((smul_eq_zero.mp h0).resolve_left hc)
