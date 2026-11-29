import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R3

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1.H3.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1.H3.R3
-- Credit: @josusanmartin
-- Differentiating a monomial lowers one exponent, so the total degree does not increase.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R3.H3 := by
  intro F
  conv_lhs => rw [MvPolynomial.as_sum F]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro v hv
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hv)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  apply Finset.sum_le_sum
  intro j _
  rw [Finsupp.tsub_apply]
  exact Nat.sub_le _ _
