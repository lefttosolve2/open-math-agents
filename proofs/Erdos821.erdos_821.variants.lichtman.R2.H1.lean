import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos821_erdos_821_variants_lichtman_R2.H1 := by
  unfold OMA.R_Erdos821_erdos_821_variants_lichtman_R2.H1
  intro h
  obtain ⟨a, b, hb, hab, hS⟩ := h
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hcast : (71568 : ℝ) * (b : ℝ) < (100000 : ℝ) * (a : ℝ) := by
    exact_mod_cast hab
  have hdec : (0.71568 : ℝ) = (71568 : ℝ) / 100000 := by
    norm_num
  have h100 : (0 : ℝ) < (100000 : ℝ) := Nat.cast_pos.mpr (by decide : 0 < 100000)
  have hratio : (0.71568 : ℝ) < (a : ℝ) / (b : ℝ) := by
    rw [hdec]
    exact (div_lt_div_iff₀ h100 hbR).mpr (by
      rw [mul_comm (a : ℝ) (100000 : ℝ)]
      exact hcast)
  let c : ℝ := ((0.71568 : ℝ) + (a : ℝ) / (b : ℝ)) / 2
  have hc_gt : (0.71568 : ℝ) < c :=
    (left_lt_add_div_two (a := (0.71568 : ℝ)) (b := (a : ℝ) / (b : ℝ))).mpr hratio
  have hc_lt : c < (a : ℝ) / (b : ℝ) :=
    (add_div_two_lt_right (a := (0.71568 : ℝ)) (b := (a : ℝ) / (b : ℝ))).mpr hratio
  refine ⟨c, hc_gt, ?_⟩
  let bad : Set ℕ := insert 0 {1}
  have hsub :
      {n : ℕ | n ^ a < Erdos821.g n ^ b} \ bad ⊆
        {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)} := by
    intro n hn
    rw [Set.mem_sdiff] at hn
    obtain ⟨hnS, hnU⟩ := hn
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hnU
    push_neg at hnU
    have hltR : (n : ℝ) ^ a < (Erdos821.g n : ℝ) ^ b := by
      rw [← Nat.cast_pow n a, ← Nat.cast_pow (Erdos821.g n) b]
      exact Nat.cast_lt.mpr hnS
    have hroot :
        ((n : ℝ) ^ a) ^ ((b : ℝ)⁻¹) < ((Erdos821.g n : ℝ) ^ b) ^ ((b : ℝ)⁻¹) :=
      Real.rpow_lt_rpow (pow_nonneg (Nat.cast_nonneg n) a) hltR (inv_pos.mpr hbR)
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n) a ((b : ℝ)⁻¹),
      ← Real.rpow_natCast_mul (Nat.cast_nonneg (Erdos821.g n)) b ((b : ℝ)⁻¹)] at hroot
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hb.ne'), Real.rpow_one,
      ← div_eq_mul_inv (a : ℝ) (b : ℝ)] at hroot
    have hbase : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (by omega : 1 < n)
    exact (Real.rpow_lt_rpow_of_exponent_lt hbase hc_lt).trans hroot
  exact Set.Infinite.mono hsub (hS.sdiff ((Set.finite_singleton (1 : ℕ)).insert 0))
