import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H3.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H3.R3
-- Credit: @joffewilliam
-- Differentiating a monomial lowers its exponents, so no monomial of the derivative has larger degree.

open EuclideanGeometry MvPolynomial
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R3.H3 := by
  intro F
  have h : pderiv 0 F = ∑ m ∈ F.support, pderiv 0 (monomial m (coeff m F)) := by
    rw [← map_sum, ← F.as_sum]
  rw [h]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hm))
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finsupp.tsub_apply]
  exact Nat.sub_le _ _
