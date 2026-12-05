import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H3_R1

-- Step opg-saturation-in-the-hypercube.R1.H3.R1.H1: hypothesis H1 of reduction opg-saturation-in-the-hypercube.R1.H3.R1
-- Credit: @ryanchard

open Filter Topology OMA.S_opg_saturation_in_the_hypercube

lemma OMA_opg_abs_le_dist_cast (a b : ℕ) : |(a : ℝ) - b| ≤ (Nat.dist a b : ℝ) := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, abs_sub_comm, abs_of_nonneg (by simp [h])]
    push_cast [h]; rfl
  · rw [Nat.dist_eq_sub_of_le_right h, abs_of_nonneg (by simp [h])]
    push_cast [h]; rfl

/-- A uniform bound `k * dist (2^(d₂-d₁) s d₁) (s d₂) ≤ 2^d₂` makes `s d / 2^d` Cauchy. -/
lemma OMA_opg_cauchy_of_dist (s : ℕ → ℕ)
    (h : ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ d₁ d₂ : ℕ, D ≤ d₁ → d₁ ≤ d₂ →
      k * Nat.dist (2 ^ (d₂ - d₁) * s d₁) (s d₂) ≤ 2 ^ d₂) :
    ∃ L : ℝ, Tendsto (fun d : ℕ => (s d : ℝ) / 2 ^ d) atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < k := lt_trans (by positivity) hk
    exact_mod_cast this
  obtain ⟨D, hD⟩ := h k hk1
  refine ⟨D, fun n hn => ?_⟩
  have h1 := hD D n le_rfl hn
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have h2 : (k : ℝ) * |((2 ^ (n - D) * s D : ℕ) : ℝ) - (s n : ℝ)| ≤ 2 ^ n := by
    calc (k : ℝ) * |((2 ^ (n - D) * s D : ℕ) : ℝ) - (s n : ℝ)|
        ≤ (k : ℝ) * (Nat.dist (2 ^ (n - D) * s D) (s n) : ℝ) :=
          mul_le_mul_of_nonneg_left (OMA_opg_abs_le_dist_cast _ _) hkpos.le
      _ ≤ 2 ^ n := by exact_mod_cast h1
  have hpow : (2 : ℝ) ^ n = 2 ^ (n - D) * 2 ^ D := by
    rw [← pow_add]; congr 1; omega
  rw [Real.dist_eq]
  have e : (s n : ℝ) / 2 ^ n - (s D : ℝ) / 2 ^ D
      = -(((2 ^ (n - D) * s D : ℕ) : ℝ) - (s n : ℝ)) / 2 ^ n := by
    rw [hpow]; push_cast; field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  rw [div_lt_iff₀ (by positivity)]
  have h3 : |((2 ^ (n - D) * s D : ℕ) : ℝ) - (s n : ℝ)| ≤ 2 ^ n / k := by
    rw [le_div_iff₀ hkpos]; linarith
  have h4 : (2 : ℝ) ^ n / k < ε * 2 ^ n := by
    rw [div_lt_iff₀ hkpos]
    have : 1 < ε * k := by rwa [div_lt_iff₀ hε, mul_comm] at hk
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith
  linarith

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H3_R1.H1 := by
  intro H h11 m hm
  exact OMA_opg_cauchy_of_dist (fun d => sat (hypercube d) (hypercube m))
    (fun k hk => H h11 m k hm hk)
