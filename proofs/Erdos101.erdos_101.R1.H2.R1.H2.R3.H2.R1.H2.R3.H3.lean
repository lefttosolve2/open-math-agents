import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R3.H3 := by
  intro F
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro m hm
  have hne : MvPolynomial.coeff m (MvPolynomial.pderiv (0 : Fin 2) F) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hne
  have hFne : MvPolynomial.coeff (m + Finsupp.single (0 : Fin 2) 1) F ≠ 0 :=
    left_ne_zero_of_mul hne
  have hmemF : m + Finsupp.single (0 : Fin 2) 1 ∈ F.support :=
    MvPolynomial.mem_support_iff.mpr hFne
  have hle : m.sum (fun _ e => e) ≤ (m + Finsupp.single (0 : Fin 2) 1).sum (fun _ e => e) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_right _ _
  exact hle.trans (MvPolynomial.le_totalDegree hmemF)
