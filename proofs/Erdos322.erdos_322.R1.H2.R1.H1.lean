import OMAReductions.R_Erdos322_erdos_322_R1_H2_R1

open Erdos322

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R1_H2_R1.H1 := by
  intro h k hk
  obtain ⟨m, hm, hN⟩ := h k hk
  have hm0 : m ≠ 0 := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
  refine ⟨(m : ℝ)⁻¹, inv_pos.mpr hmpos, Set.infinite_of_forall_exists_gt fun a => ?_⟩
  obtain ⟨n, hn, hlt⟩ := hN (a + 1)
  refine ⟨n, ?_, by omega⟩
  show (n : ℝ) ^ (m : ℝ)⁻¹ < (representationCount k n : ℝ)
  have h1 : (n : ℝ) < (representationCount k n : ℝ) ^ m := by exact_mod_cast hlt
  calc (n : ℝ) ^ (m : ℝ)⁻¹ < ((representationCount k n : ℝ) ^ m) ^ (m : ℝ)⁻¹ :=
        Real.rpow_lt_rpow (Nat.cast_nonneg n) h1 (inv_pos.mpr hmpos)
    _ = (representationCount k n : ℝ) :=
        Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hm0
