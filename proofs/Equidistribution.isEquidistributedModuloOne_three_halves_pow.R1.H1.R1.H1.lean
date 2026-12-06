import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1.H1 := by
  intro H h hh h2 h3
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk1 : 1 ≤ k := by
    by_contra hlt
    push_neg at hlt
    have hk0 : k = 0 := by omega
    subst hk0
    have : (0 : ℝ) < 2 / ε := by positivity
    linarith
  obtain ⟨N₀, hN₀⟩ := H h k hh h2 h3 hk1
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  rw [dist_zero_right]
  have hN_ge : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN))
  obtain ⟨hcos, hsin⟩ := hN₀ N hN_ge
  have hexp_split : ∀ m : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ)) =
        ((Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ) * Complex.I := by
    intro m
    have harg : (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ)) =
        (((2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hsum :
      (∑ m ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))) =
      ((∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ) +
      ((∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ) * Complex.I := by
    simp_rw [hexp_split]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_sum]
  rw [hsum, norm_div]
  have hnorm_N : ‖(N : ℂ)‖ = (N : ℝ) := by
    rw [Complex.norm_natCast]
  rw [hnorm_N]
  have hnorm_num :
      ‖((∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ) +
        ((∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ) * Complex.I‖ ≤
      |∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| +
      |∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| := by
    calc
      _ ≤ ‖((∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ)‖ +
          ‖((∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
      _ = |∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| +
          |∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 :
      (|∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| +
       |∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)|) / (N : ℝ) ≤
      2 / (k : ℝ) := by
    rw [div_le_div_iff₀ hN_pos hk_pos]
    linarith
  have h2_lt : 2 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hk_pos]
    have h3 := (div_lt_iff₀ hε).mp hk
    linarith
  calc
    _ ≤ (|∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| +
         |∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)|) / (N : ℝ) :=
      div_le_div_of_nonneg_right hnorm_num (le_of_lt hN_pos)
    _ ≤ 2 / (k : ℝ) := h1
    _ < ε := h2_lt
