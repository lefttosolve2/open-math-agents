import OMAReductions.R_oeis_a358704_R1

open Filter

lemma oma_a358704_bridge (p q : ℕ → ℕ) (B : Set ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, m ∈ B →
      ((k : ℤ) + 1) * |1 * ((q m : ℕ) : ℤ) - 2 * ((p m : ℕ) : ℤ)| < 1 * ((p m : ℕ) : ℤ)) :
    Tendsto (fun m => (q m : ℝ) / (p m : ℝ)) (atTop ⊓ principal B) (nhds 2) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨N, fun m hm hB => ?_⟩
  have h1 := hN m hm hB
  simp only [one_mul] at h1
  have h2 : ((k : ℝ) + 1) * |(q m : ℝ) - 2 * (p m : ℝ)| < (p m : ℝ) := by
    have h1' := (Int.cast_lt (R := ℝ)).mpr h1
    push_cast at h1'
    exact h1'
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have habs : (0 : ℝ) ≤ ((k : ℝ) + 1) * |(q m : ℝ) - 2 * (p m : ℝ)| := by positivity
  have hp : (0 : ℝ) < (p m : ℝ) := lt_of_le_of_lt habs h2
  have heq : ((q m : ℝ) - 2 * (p m : ℝ)) / (p m : ℝ) = (q m : ℝ) / (p m : ℝ) - 2 := by
    rw [sub_div, mul_div_assoc, div_self hp.ne', mul_one]
  rw [Real.dist_eq, ← heq, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have h3 : |(q m : ℝ) - 2 * (p m : ℝ)| < (p m : ℝ) / ((k : ℝ) + 1) := by
    rw [lt_div_iff₀ hk1]
    linarith [mul_comm ((k : ℝ) + 1) |(q m : ℝ) - 2 * (p m : ℝ)|]
  have h4 : (p m : ℝ) / ((k : ℝ) + 1) = (p m : ℝ) * (1 / ((k : ℝ) + 1)) := by ring
  have h5 : (p m : ℝ) * (1 / ((k : ℝ) + 1)) < (p m : ℝ) * ε := mul_lt_mul_of_pos_left hk hp
  linarith

theorem OMA.solution : OMA.R_oeis_a358704_R1.H1 := by
  intro h
  exact oma_a358704_bridge OMA.S_oeis_a358704.p OMA.S_oeis_a358704.q OMA.S_oeis_a358704.B h
