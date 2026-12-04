import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R1

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_variants_strict_bound_R1_H2_R1.H1 := by
  intro h n hn
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_succ n)
  have h2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hlog : 0 < Real.log (Nat.nth Nat.Prime n : ℝ) := Real.log_pos (by linarith)
  have hsq : 0 < (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 := by positivity
  have hh := h n hn
  unfold CramerConjecture.cramerRatio primeGap
  rw [Nat.cast_sub hmono, div_lt_one hsq]
  linarith
