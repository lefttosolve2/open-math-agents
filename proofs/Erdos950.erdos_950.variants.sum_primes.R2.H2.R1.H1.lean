import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1

/-! Proof of the prime-rank and rational-precision reduction step `R2.H2.R1.H1`. -/

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := lt_trans (div_pos one_pos hε) hk
  have hk_one : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hk_pos_real)
  obtain ⟨M₀, hM₀⟩ := h k hk_one
  have hkε : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) * (1 + ε) := by
    have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    push_cast
    linarith
  filter_upwards [Nat.tendsto_primeCounting'.eventually (Filter.eventually_ge_atTop M₀)] with x hx
  rw [OMA.R_Erdos950_erdos_950_variants_sum_primes_R2.sum_primes_by_rank]
  have hM := hM₀ (Nat.primeCounting' x) hx
  have hstep : (k : ℝ) * (∑ i ∈ Finset.range (Nat.primeCounting' x),
      Erdos950.f (Nat.nth Nat.Prime i)) ≤
      (k : ℝ) * ((1 + ε) * (Nat.primeCounting' x : ℝ)) := by
    calc
      (k : ℝ) * (∑ i ∈ Finset.range (Nat.primeCounting' x),
          Erdos950.f (Nat.nth Nat.Prime i))
          ≤ ((k + 1 : ℕ) : ℝ) * (Nat.primeCounting' x : ℝ) := hM
      _ ≤ ((k : ℝ) * (1 + ε)) * (Nat.primeCounting' x : ℝ) :=
          mul_le_mul_of_nonneg_right hkε (Nat.cast_nonneg _)
      _ = (k : ℝ) * ((1 + ε) * (Nat.primeCounting' x : ℝ)) := mul_assoc _ _ _
  exact le_of_mul_le_mul_left hstep hk_pos_real
