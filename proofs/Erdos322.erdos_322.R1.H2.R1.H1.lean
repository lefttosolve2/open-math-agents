import OMAReductions.R_Erdos322_erdos_322_R1_H2_R1

open Erdos322

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R1_H2_R1.H1 := by
  intro h k hk
  obtain ⟨m, hm1, hm⟩ := h k hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨(1 : ℝ) / (m : ℝ), by positivity, ?_⟩
  refine Set.infinite_of_forall_exists_gt ?_
  intro N
  obtain ⟨n, hnN, hlt⟩ := hm (N + 1)
  refine ⟨n, ?_, by omega⟩
  simp only [Set.mem_setOf_eq]
  have hltR : (n : ℝ) < ((representationCount k n : ℝ)) ^ m := by exact_mod_cast hlt
  have hpow := Real.rpow_lt_rpow (Nat.cast_nonneg n) hltR (by positivity : (0 : ℝ) < 1 / (m : ℝ))
  have hrhs : (((representationCount k n : ℝ)) ^ m) ^ ((1 : ℝ) / (m : ℝ)) = (representationCount k n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    simp [hm_pos.ne']
  rwa [hrhs] at hpow
