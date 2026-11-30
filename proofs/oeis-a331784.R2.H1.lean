import OMAReductions.R_oeis_a331784_R2

namespace A8A331784

theorem gen (a b : ℕ → ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ a n ∧
      m * b n ≤ (m + 1) * a n ∧ m * a n ≤ (m + 1) * b n) :
    Filter.Tendsto (fun n : ℕ => (b n : ℝ) / (a n : ℝ)) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h (k + 1) (by omega)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n hn
  have ha : (0:ℝ) < a n := by exact_mod_cast h1
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have h2' : ((k:ℝ) + 1) * b n ≤ ((k:ℝ) + 1 + 1) * a n := by exact_mod_cast h2
  have h3' : ((k:ℝ) + 1) * a n ≤ ((k:ℝ) + 1 + 1) * b n := by exact_mod_cast h3
  have hk' : 1 < ε * ((k:ℝ) + 1) := by
    rw [div_lt_iff₀ hk1] at hk; linarith
  rw [Real.dist_eq, abs_lt, div_sub_one ha.ne', lt_div_iff₀ ha, div_lt_iff₀ ha]
  constructor
  · nlinarith [mul_lt_mul_of_pos_right hk' ha]
  · nlinarith [mul_lt_mul_of_pos_right hk' ha]

end A8A331784

theorem OMA.solution : OMA.R_oeis_a331784_R2.H1 :=
  fun h => A8A331784.gen OMA.S_oeis_a331784.a OMA.S_oeis_a331784.b h
