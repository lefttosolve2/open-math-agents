import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3.H1 := by
  intro S T₀ a b d habd e he
  obtain ⟨hab, hvec, hd⟩ := habd e he
  have hda_units : d e.1 e.2.1 * a e.1 e.2.2 = b e.2.1 e.2.2 := by
    rw [hd, div_mul_cancel]
  have hda : (d e.1 e.2.1 : ℝ) * (a e.1 e.2.2 : ℝ) = (b e.2.1 e.2.2 : ℝ) := by
    simpa [Units.val_mul] using congrArg ((↑) : ℝˣ → ℝ) hda_units
  have hmul : (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 := by
    linarith
  have hne : (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    norm_num at hmul
  have hdisp : (e.2.2 : EuclideanSpace ℝ (Fin 2)) - (e.1 : EuclideanSpace ℝ (Fin 2)) =
      (b e.2.1 e.2.2 : ℝ) • ((e.2.1 : EuclideanSpace ℝ (Fin 2)) - (e.1 : EuclideanSpace ℝ (Fin 2))) := by
    have ha_eq : (a e.1 e.2.2 : ℝ) = 1 - (b e.2.1 e.2.2 : ℝ) := by linarith
    rw [← hvec, ha_eq, sub_smul, one_smul, smul_sub]
    abel
  exact ⟨hne, hmul, hdisp⟩
