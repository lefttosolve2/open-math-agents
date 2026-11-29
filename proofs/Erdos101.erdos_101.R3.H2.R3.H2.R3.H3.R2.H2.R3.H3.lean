import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H2.R3.H3
-- Credit: @vantawhiteout
-- H3 := ∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 0 F).totalDegree ≤ F.totalDegree

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R3.H3 := by
  intro F
  classical
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro m hm
  have hcoeff : MvPolynomial.coeff m (MvPolynomial.pderiv 0 F) ≠ 0 :=
    (MvPolynomial.mem_support_iff).1 hm
  rw [MvPolynomial.coeff_pderiv] at hcoeff
  have hcoeff0 : MvPolynomial.coeff (m + Finsupp.single 0 1) F ≠ 0 := by
    intro hz
    simp [hz] at hcoeff
  have hmem : m + Finsupp.single 0 1 ∈ F.support := (MvPolynomial.mem_support_iff).2 hcoeff0
  calc
    (m.sum fun x e => e) ≤ (m + Finsupp.single 0 1).sum fun x e => e := by
      simp [Finsupp.sum_add_index]
    _ ≤ F.support.sup (fun s : Fin 2 →₀ ℕ => s.sum fun x e => e) :=
      Finset.le_sup (s := F.support) (f := fun s : Fin 2 →₀ ℕ => s.sum fun x e => e) hmem
