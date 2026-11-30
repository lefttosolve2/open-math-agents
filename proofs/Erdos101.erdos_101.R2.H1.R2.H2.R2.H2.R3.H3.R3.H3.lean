import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3_H3_R3

open MvPolynomial Finsupp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3_H3_R3.H3 := by
  intro F
  conv_lhs => rw [totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hcoeff : coeff m (pderiv 0 F) ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_pderiv] at hcoeff
  have hsrc : coeff (m + single 0 1) F ≠ 0 := left_ne_zero_of_mul hcoeff
  have hmem : m + single 0 1 ∈ F.support := MvPolynomial.mem_support_iff.mpr hsrc
  have hle : ((m + single 0 1).sum fun _ e => e) ≤ F.totalDegree := le_totalDegree hmem
  have hadd : (m + single 0 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [sum_add_index', sum_single_index]
    · rfl
    · intro; rfl
    · intro _ _ _; rfl
  omega
