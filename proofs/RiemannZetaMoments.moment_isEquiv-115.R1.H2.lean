import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_115_R1
import Mathlib.Tactic
-- Step RiemannZetaMoments.moment_isEquiv-115.R1.H2: hypothesis H2 of reduction RiemannZetaMoments.moment_isEquiv-115.R1
-- Credit: @ehsanmok
-- Direct computation: the product is 1/24 * 1/120 * 2/720 * 6/5040 = 1/870912000 = 24024/16!.

open scoped Nat

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1.H2 := by
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1.H2
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  norm_num
