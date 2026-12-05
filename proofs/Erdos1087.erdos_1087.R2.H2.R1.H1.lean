import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R1

open Filter Asymptotics Finset Erdos1087
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R1.H1 := by
  intro h ε hε
  set m := max 1 (Nat.ceil (1 / ε))
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge : 1 / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil (1 / ε)) (by exact_mod_cast le_max_right 1 _)
  have hinv_le : (1 : ℝ) / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have h1 := (div_le_iff₀ hε).mp hm_ge
    linarith
  obtain ⟨C, hC1, hC⟩ := h m hm1
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  refine ⟨(C : ℝ) ^ ((1 : ℝ) / (m : ℝ)), Real.rpow_pos_of_pos hC_pos _, ?_⟩
  intro P
  by_cases hP3 : 3 ≤ P.card
  · have hPge1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.card)
    have hpowR : (((P.powersetCard 3).filter HasRepeatedDistance).card : ℝ) ^ m ≤
        (C : ℝ) * (P.card : ℝ) ^ (2 * m + 1) := by
      exact_mod_cast hC P hP3
    have hroot := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) m) hpowR
      (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    have hlhs : ((((P.powersetCard 3).filter HasRepeatedDistance).card : ℝ) ^ m) ^ ((1 : ℝ) / (m : ℝ)) =
        (((P.powersetCard 3).filter HasRepeatedDistance).card : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hm_pos.ne', Real.rpow_one]
    have hrhs : ((C : ℝ) * (P.card : ℝ) ^ (2 * m + 1)) ^ ((1 : ℝ) / (m : ℝ)) =
        (C : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * (P.card : ℝ) ^ (2 + (1 : ℝ) / (m : ℝ)) := by
      rw [Real.mul_rpow hC_pos.le (pow_nonneg (Nat.cast_nonneg _) _)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      push_cast
      field_simp [hm_pos.ne']
    rw [hlhs, hrhs] at hroot
    have hmono : (P.card : ℝ) ^ (2 + (1 : ℝ) / (m : ℝ)) ≤ (P.card : ℝ) ^ (2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hPge1 (by linarith)
    exact le_trans hroot (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hC_pos.le _))
  · have hempty : P.powersetCard 3 = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    rw [hempty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (Real.rpow_nonneg hC_pos.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
