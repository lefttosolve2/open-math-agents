import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R1_H3_R3

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R1.H3.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R1.H3.R3
-- Credit: @DataCraftsmanAU
-- Adapted from proofs/Erdos101.erdos_101.R1.H2.R1.H1.R3.H2.R3.H3.R3.H2.lean (merged, credit: @HomelessNoodles):
-- a partial derivative does not raise the total degree.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R1_H3_R3.H2 := by
  intro F
  conv_lhs => rw [F.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum fun j _ => by simp [Finsupp.tsub_apply]
