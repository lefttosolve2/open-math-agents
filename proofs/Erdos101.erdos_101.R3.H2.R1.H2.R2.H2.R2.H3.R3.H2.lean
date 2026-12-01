import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2_H3_R3
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R2.H3.R3.H2: a partial derivative has total degree at most the total degree of the polynomial.
-- Credit: @amarkowski999

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2_H3_R3.H2 := by
  intro F
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  have hcoeff : F.coeff (m + Finsupp.single (1 : Fin 2) 1) ≠ 0 := by
    have h := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at h
    exact (mul_ne_zero_iff.mp h).1
  have hle : (m + Finsupp.single (1 : Fin 2) 1).sum (fun _ e => e) ≤ F.totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
  have hsum : (m + Finsupp.single (1 : Fin 2) 1).sum (fun _ e => e)
      = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (by intro a; rfl) (by intro a b1 b2; rfl)]
    simp
  omega
