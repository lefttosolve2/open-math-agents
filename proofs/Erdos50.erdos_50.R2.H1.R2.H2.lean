import OMAReductions.R_Erdos50_erdos_50_R2_H1_R2

open UniqueFactorizationMonoid

private theorem ratio_eq (n : ℕ) (hn : 0 < n) :
    (n.totient : ℚ) / n = ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.totient_eq_mul_prod_factors, mul_comm (n : ℚ), mul_div_cancel_right₀ _ hnQ]

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H1_R2.H2 := by
  intro d hd
  let r := radical d
  have hr : 0 < r := Nat.radical_pos d
  refine ⟨r, squarefree_radical, hr, Nat.radical_le_self_iff.mpr hd.ne', ?_⟩
  have heq : (r.totient : ℚ) / r = (d.totient : ℚ) / d := by
    rw [ratio_eq r hr, ratio_eq d hd, show r.primeFactors = d.primeFactors from Nat.primeFactors_radical d]
  simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun q : ℚ => (q : ℝ)) heq
