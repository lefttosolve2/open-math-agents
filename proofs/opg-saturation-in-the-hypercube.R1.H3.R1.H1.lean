import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H3_R1

/-!
Proves the bridging step H1: if the dyadic natural-number bound
`k * Nat.dist (2^(d₂-d₁) * sat_{d₁}) sat_{d₂} ≤ 2^d₂` holds eventually for every `k ≥ 1`,
then `sat (hypercube d) (hypercube m) / 2^d` converges in `ℝ`.
The bound says `|s_{d₁} - s_{d₂}| ≤ 1/k` for `s_d = sat_d / 2^d`, so the sequence is Cauchy,
and it converges because `ℝ` is complete. The hypothesis `sat(Q3,Q3) = 11` is only passed through.
-/

namespace OMAProofSatHypercubeH1

theorem abs_sub_le_dist (a b : ℕ) : |(a : ℝ) - b| ≤ (Nat.dist a b : ℝ) := by
  unfold Nat.dist
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (by simp [h])]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (by simp [h])]

end OMAProofSatHypercubeH1

open Filter OMA.S_opg_saturation_in_the_hypercube in
theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H3_R1.H1 := by
  intro hD h11 m hm
  set f : ℕ → ℕ := fun d => sat (hypercube d) (hypercube m) with hf
  set u : ℕ → ℝ := fun d => (f d : ℝ) / 2 ^ d with hu
  suffices hc : CauchySeq u from cauchySeq_tendsto_of_complete hc
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < k := lt_trans (by positivity) hk
    exact_mod_cast this
  obtain ⟨D, hDk⟩ := hD h11 m k hm hk1
  refine ⟨D, fun n hn => ?_⟩
  have key := hDk D n le_rfl hn
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hrew : u D = ((2 ^ (n - D) * f D : ℕ) : ℝ) / 2 ^ n := by
    simp only [hu]
    push_cast
    rw [show (2 : ℝ) ^ n = 2 ^ (n - D) * 2 ^ D by rw [← pow_add, Nat.sub_add_cancel hn]]
    rw [mul_div_mul_left _ _ (by positivity)]
  have hkey : (k : ℝ) * (Nat.dist (2 ^ (n - D) * f D) (f n) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast key
  rw [Real.dist_eq, hrew, abs_sub_comm]
  simp only [hu]
  rw [← sub_div, abs_div, abs_of_pos h2, div_lt_iff₀ h2]
  have hab := OMAProofSatHypercubeH1.abs_sub_le_dist (2 ^ (n - D) * f D) (f n)
  have hεk : 1 < ε * k := by rwa [div_lt_iff₀ hε, mul_comm] at hk
  calc |((2 ^ (n - D) * f D : ℕ) : ℝ) - (f n : ℝ)|
      ≤ (Nat.dist (2 ^ (n - D) * f D) (f n) : ℝ) := hab
    _ ≤ 2 ^ n / k := by rw [le_div_iff₀ hkpos, mul_comm]; exact hkey
    _ < ε * 2 ^ n := by
        rw [div_lt_iff₀ hkpos]
        nlinarith
