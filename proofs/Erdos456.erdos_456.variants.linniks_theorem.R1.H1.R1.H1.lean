import OMAReductions.R_Erdos456_erdos_456_variants_linniks_theorem_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos456_erdos_456_variants_linniks_theorem_R1_H1_R1.H1 := by
  obtain ⟨p, hp, hp_large, hcong⟩ :=
    Nat.exists_prime_gt_modEq_one 1 (Nat.factorial_ne_zero 1000)
  refine ⟨(p : ℝ), 1, by exact_mod_cast hp_large.le, le_rfl, ?_⟩
  intro M hM hmax
  refine ⟨p, hp, (Nat.dvd_factorial hM hmax).trans hcong.symm.dvd', ?_⟩
  simpa only [pow_one] using
    (le_mul_of_one_le_right (Nat.cast_nonneg p : 0 ≤ (p : ℝ))
      (by exact_mod_cast hM : (1 : ℝ) ≤ M))
