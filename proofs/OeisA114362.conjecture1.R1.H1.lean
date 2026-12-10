import OMAReductions.R_OeisA114362_conjecture1_R1
theorem OMA.solution : OMA.R_OeisA114362_conjecture1_R1.H1 := by
  intro n hn A
  have hre : 1 < ((n : ℂ)).re := by simp; exact_mod_cast hn
  have hsum : Summable (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) ^ n) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hn)
  refine ⟨?_, ?_⟩
  · rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
    show _ = ((∑' m : ℕ, 1 / ((m + 1 : ℕ) : ℝ) ^ n : ℝ) : ℂ)
    rw [Complex.ofReal_tsum]
    congr 1
    ext m
    push_cast
    rw [Complex.cpow_natCast]
  · exact hsum.tsum_pos (fun m => by positivity) 0 (by positivity)
