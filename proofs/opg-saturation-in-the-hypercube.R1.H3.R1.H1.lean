import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H3_R1

open Filter Topology OMA.S_opg_saturation_in_the_hypercube

theorem satQbridge_dist_bound (k A B n : ℕ) (hk : 1 ≤ k) (h : k * Nat.dist A B ≤ 2 ^ n) :
    |(B : ℝ) - (A : ℝ)| ≤ (2 : ℝ) ^ n / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hk0]
  rcases le_total A B with hAB | hBA
  · rw [Nat.dist_eq_sub_of_le hAB] at h
    have hc : ((k * (B - A) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub hAB, Nat.cast_pow, Nat.cast_ofNat] at hc
    have hAB' : (A : ℝ) ≤ B := by exact_mod_cast hAB
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [Nat.dist_eq_sub_of_le_right hBA] at h
    have hc : ((k * (A - B) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub hBA, Nat.cast_pow, Nat.cast_ofNat] at hc
    have hBA' : (B : ℝ) ≤ A := by exact_mod_cast hBA
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H3_R1.H1 := by
  intro hC h11 m hm
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨D, hD⟩ := hC h11 m (j + 1) hm (by omega)
  refine ⟨D, fun n hn => ?_⟩
  have hb := satQbridge_dist_bound (j + 1) (2 ^ (n - D) * sat (hypercube D) (hypercube m))
    (sat (hypercube n) (hypercube m)) n (by omega) (hD D n le_rfl hn)
  push_cast at hb
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  have hpow : (2 : ℝ) ^ n = 2 ^ (n - D) * 2 ^ D := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have heq : (sat (hypercube n) (hypercube m) : ℝ) / 2 ^ n -
      (sat (hypercube D) (hypercube m) : ℝ) / 2 ^ D =
      ((sat (hypercube n) (hypercube m) : ℝ) -
        2 ^ (n - D) * (sat (hypercube D) (hypercube m) : ℝ)) / 2 ^ n := by
    rw [hpow]
    field_simp
  rw [Real.dist_eq, heq, abs_div, abs_of_pos h2n]
  calc |(sat (hypercube n) (hypercube m) : ℝ) -
          2 ^ (n - D) * (sat (hypercube D) (hypercube m) : ℝ)| / 2 ^ n
      ≤ 2 ^ n / ((j : ℝ) + 1) / 2 ^ n := div_le_div_of_nonneg_right hb h2n.le
    _ = 1 / ((j : ℝ) + 1) := by
      rw [div_div, mul_comm, ← div_div, div_self h2n.ne']
    _ < ε := hj
