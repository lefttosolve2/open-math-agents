import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_115_R1
import Mathlib

-- Finite product identity: both sides equal 1 / 870912000.
theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1.H2 := by
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1.H2
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  norm_num
