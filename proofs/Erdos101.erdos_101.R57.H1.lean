import OMAReductions.R_Erdos101_erdos_101_R57
import Mathlib

-- Step Erdos101.erdos_101.R57.H1: hypothesis H1 of reduction Erdos101.erdos_101.R57
-- Credit: @ryanchard

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R57.H1 := by
  intro S B _ L₁ _ L₂ _ L₃ _ L₄ _ A₁ A₂ B₁ B₂ C₁ C₂ H H' hA1 hB1 hC1 hA1' hC2 hB2 hB1' hC2' hA2
    hC1' hB2' hA2' k3 k2 k1 k4 k5 k6
  have e3a := k3 A₂ hA2
  have e3b := k3 C₂ hC2'
  have e2b := k2 B₂ hB2
  have e2c := k2 C₂ hC2
  have e1c := k1 C₁ hC1
  have e1b := k1 B₁ hB1
  have f4c := k4 C₁ hC1'
  have f4b := k4 B₂ hB2'
  have f5a := k5 A₂ hA2
  have f5c := k5 C₂ hC2'
  have f6c := k6 C₂ hC2
  have f6b := k6 B₂ hB2
  have g1 : (H 0 - A₁ 0) * (H 0 - A₂ 0) + (H 1 - A₁ 1) * (H 1 - A₂ 1) =
      (H 0 - B₁ 0) * (H 0 - B₂ 0) + (H 1 - B₁ 1) * (H 1 - B₂ 1) := by
    linear_combination -e3a + e2b
  have g1b : (H 0 - B₁ 0) * (H 0 - B₂ 0) + (H 1 - B₁ 1) * (H 1 - B₂ 1) =
      (H 0 - C₁ 0) * (H 0 - C₂ 0) + (H 1 - C₁ 1) * (H 1 - C₂ 1) := by
    linear_combination e3b - e2b + e1c
  have g2 : (H' 0 - A₁ 0) * (H' 0 - A₂ 0) + (H' 1 - A₁ 1) * (H' 1 - A₂ 1) =
      (H' 0 - B₁ 0) * (H' 0 - B₂ 0) + (H' 1 - B₁ 1) * (H' 1 - B₂ 1) := by
    linear_combination f6b - f5a
  have g2b : (H' 0 - B₁ 0) * (H' 0 - B₂ 0) + (H' 1 - B₁ 1) * (H' 1 - B₂ 1) =
      (H' 0 - C₁ 0) * (H' 0 - C₂ 0) + (H' 1 - C₁ 1) * (H' 1 - C₂ 1) := by
    linear_combination f6c - f6b + f5a + f4c
  have r1 : (H 0 - H' 0) * ((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)) +
      (H 1 - H' 1) * ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) = 0 := by
    linear_combination g2 - g1
  have r2 : (H 0 - H' 0) * ((B₁ 0 + B₂ 0) - (C₁ 0 + C₂ 0)) +
      (H 1 - H' 1) * ((B₁ 1 + B₂ 1) - (C₁ 1 + C₂ 1)) = 0 := by
    linear_combination g2b - g1b
  refine ⟨⟨g1, g1b⟩, ⟨g2, g2b⟩, ⟨r1, r2⟩, ?_⟩
  intro H'' hv g3
  set v0 := (A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0) with hv0
  set v1 := (A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1) with hv1
  have hu : (H' 0 - H 0) * v0 + (H' 1 - H 1) * v1 = 0 := by
    linear_combination -r1
  have hw : (H'' 0 - H 0) * v0 + (H'' 1 - H 1) * v1 = 0 := by
    rw [hv0, hv1]
    linear_combination g1 - g3
  have c0 : ((H' 0 - H 0) * (H'' 1 - H 1) - (H' 1 - H 1) * (H'' 0 - H 0)) * v0 = 0 := by
    linear_combination (H'' 1 - H 1) * hu - (H' 1 - H 1) * hw
  have c1 : ((H' 0 - H 0) * (H'' 1 - H 1) - (H' 1 - H 1) * (H'' 0 - H 0)) * v1 = 0 := by
    linear_combination (H' 0 - H 0) * hw - (H'' 0 - H 0) * hu
  have csq : ((H' 0 - H 0) * (H'' 1 - H 1) - (H' 1 - H 1) * (H'' 0 - H 0)) ^ 2 *
      (v0 ^ 2 + v1 ^ 2) = 0 := by
    linear_combination
      ((H' 0 - H 0) * (H'' 1 - H 1) - (H' 1 - H 1) * (H'' 0 - H 0)) * v0 * c0 +
      ((H' 0 - H 0) * (H'' 1 - H 1) - (H' 1 - H 1) * (H'' 0 - H 0)) * v1 * c1
  rcases mul_eq_zero.mp csq with h | h
  · exact pow_eq_zero_iff (by norm_num) |>.mp h
  · exact absurd h hv
