import OMAStatements.S_mse_606172
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_606172.main := by
  intro u x h
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  have step : ∀ n ≥ N, |u (n + 1) - x| ≤ |u n - x| / 2 + ε / 4 := by
    intro n hn
    have h1 := hN n hn
    simp only [Real.dist_eq] at h1
    have e : u (n + 1) - x = ((u n - x) + (2 * u (n + 1) - u n - x)) / 2 := by ring
    rw [e, abs_div, abs_two]
    have := abs_add_le (u n - x) (2 * u (n + 1) - u n - x)
    linarith
  have bound : ∀ k : ℕ, |u (N + k) - x| ≤ |u N - x| / 2 ^ k + ε / 2 := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, div_one]
      linarith
    | succ m ih =>
      have hs := step (N + m) (by omega)
      rw [show N + (m + 1) = N + m + 1 by omega, pow_succ]
      have h2 : |u N - x| / (2 ^ m * 2) = |u N - x| / 2 ^ m / 2 := by rw [div_div]
      rw [h2]
      linarith
  have ht : Filter.Tendsto (fun k : ℕ => |u N - x| / 2 ^ k) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨K, hK⟩ := (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists
  refine ⟨N + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
  rw [Real.dist_eq]
  have hb := bound k
  have hk : |u N - x| / 2 ^ k ≤ |u N - x| / 2 ^ K :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith
