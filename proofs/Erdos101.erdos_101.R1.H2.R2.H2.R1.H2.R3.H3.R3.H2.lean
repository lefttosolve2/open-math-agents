import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R1.H2.R3.H3.R3.H2: a partial derivative has total degree at most the total degree of the polynomial.
-- Credit: @amarkowski999

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R3.H2 := by
  intro F
  classical
  conv_lhs => rw [MvPolynomial.as_sum F]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hle : (m - Finsupp.single 1 1).sum (fun _ e => e) ≤ m.sum (fun _ e => e) :=
    Finsupp.sum_le_sum_index (f₁ := m - Finsupp.single 1 1) (f₂ := m) (h := fun _ e => e)
      tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)
  exact hle.trans (MvPolynomial.le_totalDegree hm)
