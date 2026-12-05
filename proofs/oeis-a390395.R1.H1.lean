import OMAReductions.R_oeis_a390395_R1

namespace RatioLimit

theorem tendsto_of_int (p q : ℕ) (hq : 0 < q) (f g : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |(q : ℤ) * (f n : ℤ) - (p : ℤ) * (g n : ℤ)| < (q : ℤ) * (g n : ℤ)) :
    Filter.Tendsto (fun n => (f n : ℝ) / (g n : ℝ)) Filter.atTop (nhds ((p : ℝ) / (q : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 : ((k : ℝ) + 1) * |(q : ℝ) * (f n : ℝ) - (p : ℝ) * (g n : ℝ)| < (q : ℝ) * (g n : ℝ) := by
    exact_mod_cast h1
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  have k0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have qg : (0 : ℝ) < (q : ℝ) * (g n : ℝ) := lt_of_le_of_lt (by positivity) h2
  have g0 : (0 : ℝ) < (g n : ℝ) := pos_of_mul_pos_right qg q0.le
  have e : (f n : ℝ) / (g n : ℝ) - (p : ℝ) / (q : ℝ)
      = ((q : ℝ) * (f n : ℝ) - (p : ℝ) * (g n : ℝ)) / ((q : ℝ) * (g n : ℝ)) := by
    rw [div_sub_div _ _ g0.ne' q0.ne']
    congr 1 <;> ring
  rw [Real.dist_eq, e, abs_div, abs_of_pos qg]
  refine lt_trans ?_ hk
  rw [div_lt_div_iff₀ qg k0, one_mul, mul_comm]
  exact h2

end RatioLimit

theorem OMA.solution : OMA.R_oeis_a390395_R1.H1 := by
  intro h
  have t := RatioLimit.tendsto_of_int 1 2 (by omega) (fun n => OMA.S_oeis_a390395.a n) (fun n => n)
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using h)
  simpa only [Nat.cast_one, Nat.cast_ofNat] using t
