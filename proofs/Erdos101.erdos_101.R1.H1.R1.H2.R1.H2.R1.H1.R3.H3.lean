import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3
-- Credit: @ultimatechris
-- H3 := ∀ (a b : EuclideanSpace ℝ (Fin 2)), a ≠ b → ∀ c : ℝ, c ≠ 0 → a + c • (b - a) ≠ a

namespace OMA.P_Erdos101_affine

-- A point moved a nonzero multiple of (b - a) leaves a.
lemma displacement_ne (a b : EuclideanSpace ℝ (Fin 2)) (h : a ≠ b) (c : ℝ) (hc : c ≠ 0) :
    a + c • (b - a) ≠ a := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  have hs : c • (b - a) ≠ 0 := smul_ne_zero hc hba
  intro H
  have H' : a + c • (b - a) = a + 0 := by rw [add_zero]; exact H
  exact hs (add_left_cancel H')

end OMA.P_Erdos101_affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro a b h c hc
  exact OMA.P_Erdos101_affine.displacement_ne a b h c hc

