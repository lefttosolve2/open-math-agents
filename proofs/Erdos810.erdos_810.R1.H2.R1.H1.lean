import OMAReductions.R_Erdos810_erdos_810_R1_H2_R1

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos810_erdos_810_R1_H2_R1.H1 := by
  rintro ⟨C, K, hC, hK⟩
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨(C : ℝ)⁻¹, inv_pos.mpr hC_pos, eventually_atTop.mpr ⟨K, fun k hk => ?_⟩⟩
  obtain ⟨G, color, hbound, hrain⟩ := hK k hk
  refine ⟨G, color, ?_, hrain⟩
  have hnat : ((2 ^ (2 * k) : ℕ) : ℝ) ≤ ((C * G.edgeSet.ncard : ℕ) : ℝ) := by
    exact_mod_cast hbound
  have hpow : ((2 ^ k : ℕ) : ℝ) ^ 2 = ((2 ^ (2 * k) : ℕ) : ℝ) := by
    push_cast
    rw [← pow_mul, mul_comm k 2]
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hC_pos]
  push_cast at hnat ⊢
  linarith
