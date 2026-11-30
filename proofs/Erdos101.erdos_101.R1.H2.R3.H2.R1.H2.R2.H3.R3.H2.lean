import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R2_H3_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Partial derivatives do not increase total degree

Hypothesis H2 of
`Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R2.H3.R3`:
`(pderiv 1 F).totalDegree ≤ F.totalDegree`.
-/

-- Credit: @tkx2bank-cyber

open MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R2_H3_R3.H2 := by
  intro F
  have hdeg : ∀ v ∈ F.support, (v.sum fun _ e => e) ≤ F.totalDegree :=
    fun _ hv => le_totalDegree hv
  have hp : pderiv (1 : Fin 2) F =
      ∑ v ∈ F.support, pderiv (1 : Fin 2) (monomial v (coeff v F)) := by
    conv_lhs => rw [as_sum F]
    exact map_sum (pderiv (1 : Fin 2)) _ _
  rw [hp]
  refine totalDegree_finsetSum_le ?_
  intro v hv
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  change (v - Finsupp.single (1 : Fin 2) 1).sum (fun _ e => e) ≤ F.totalDegree
  refine (Finsupp.sum_le_sum_index ?_ ?_ ?_).trans (hdeg v hv)
  · intro i
    exact Nat.sub_le _ _
  · intro i _
    exact monotone_id
  · intro i _
    rfl
