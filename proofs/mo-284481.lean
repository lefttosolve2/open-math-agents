import OMAStatements.S_mo_284481
import Mathlib

-- Problem mo-284481: counterexample F_N = 1 / N^N, G_N = N (suggested in a comment on the
-- MathOverflow question). Then |F_N|^{1/N} = 1/N → 0, N^{1/N} → 1, and since
-- (N+1)^{N+1} ≤ 6 N^{N+1} (from (1 + 1/N)^N ≤ e < 3), we get
-- |F_N| ≤ 6 |G_N| |F_{N+1}| ≤ 6 |G_N| ∑_{k > N} |F_k| for N ≥ 1; but F_N is never zero.

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_284481.main := by
  intro h
  have hF : ∀ N : ℕ, ‖((N : ℂ) ^ N)⁻¹‖ = ((N : ℝ) ^ N)⁻¹ := by
    intro N; simp [norm_inv, norm_pow]
  have hpos : ∀ m : ℕ, 0 < (m : ℝ) ^ m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · positivity
  -- summability of m ↦ (m^m)⁻¹
  have hsum : Summable (fun m : ℕ => ((m : ℝ) ^ m)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun m => (inv_pos.2 (hpos m)).le) (fun m => ?_)
      (Real.summable_pow_div_factorial 1)
    rw [one_pow, one_div]
    apply inv_anti₀ (by positivity)
    exact_mod_cast Nat.factorial_le_pow m
  -- key inequality
  have key : ∀ N : ℕ, 1 ≤ N → ((N : ℝ) ^ N)⁻¹ ≤ 6 * N * (((N + 1 : ℕ) : ℝ) ^ (N + 1))⁻¹ := by
    intro N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have h3 : (1 + 1 / (N : ℝ)) ^ N ≤ 3 := by
      have h1 : 1 + 1 / (N : ℝ) ≤ Real.exp (1 / N) := by
        have := Real.add_one_le_exp (1 / (N : ℝ)); linarith
      calc (1 + 1 / (N : ℝ)) ^ N ≤ Real.exp (1 / N) ^ N :=
            pow_le_pow_left₀ (by positivity) h1 N
        _ = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; congr 1; field_simp
        _ ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
    have hpow : ((N : ℝ) + 1) ^ N ≤ 3 * (N : ℝ) ^ N := by
      have : ((N : ℝ) + 1) ^ N = (N : ℝ) ^ N * (1 + 1 / (N : ℝ)) ^ N := by
        rw [← mul_pow]; congr 1; field_simp
      rw [this]
      have := pow_pos hN0 N
      nlinarith
    have hbig : ((N : ℝ) + 1) ^ (N + 1) ≤ 6 * N * (N : ℝ) ^ N := by
      rw [pow_succ]
      have := pow_pos hN0 N
      have h2 : (N : ℝ) + 1 ≤ 2 * N := by linarith
      calc ((N : ℝ) + 1) ^ N * ((N : ℝ) + 1) ≤ (3 * (N : ℝ) ^ N) * (2 * N) :=
            mul_le_mul hpow h2 (by positivity) (by positivity)
        _ = 6 * N * (N : ℝ) ^ N := by ring
    push_cast
    have hp1 : 0 < ((N : ℝ) + 1) ^ (N + 1) := by positivity
    have hp2 := pow_pos hN0 N
    rw [inv_le_iff_one_le_mul₀ hp2, ← div_eq_mul_inv, mul_comm, ← mul_div_assoc,
      one_le_div hp1]
    linarith [hbig]
  have c1 : Tendsto (fun N : ℕ => ‖((N : ℂ) ^ N)⁻¹‖ ^ (1 / (N : ℝ))) atTop (𝓝 0) := by
    -- condition (i)
      have hlim : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [hF, Real.inv_rpow (hpos N).le, one_div,
        Real.pow_rpow_inv_natCast (Nat.cast_nonneg N) (by omega)]
  have c2 : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ‖(N : ℂ)‖ ^ (1 / (N : ℝ)) ≤ 1 + ε := by
    -- condition (ii)
      intro ε hε
      have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / (N : ℝ))) atTop (𝓝 1) :=
        tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
      filter_upwards [hlim.eventually (Iic_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with N hN
      simpa using hN
  have c3 : ∃ N₀ : ℕ, ∃ C > (0 : ℝ), ∀ N ≥ N₀, ‖((N : ℂ) ^ N)⁻¹‖ ≤ C * ‖(N : ℂ)‖ * ∑' k : ℕ, ‖(((N + 1 + k : ℕ) : ℂ) ^ (N + 1 + k))⁻¹‖ := by
    -- condition (iii)
      refine ⟨1, 6, by norm_num, fun N hN => ?_⟩
      have hs : Summable (fun k : ℕ => ‖((((N + 1 + k : ℕ) : ℂ)) ^ (N + 1 + k))⁻¹‖) := by
        simp only [hF]
        have := (summable_nat_add_iff (N + 1)).2 hsum
        refine this.congr (fun k => ?_)
        rw [add_comm k]
      have hle := hs.le_tsum 0 (fun j _ => norm_nonneg _)
      simp only [hF] at hle ⊢
      have hG : ‖(N : ℂ)‖ = N := by simp
      rw [hG]
      calc ((N : ℝ) ^ N)⁻¹ ≤ 6 * N * (((N + 1 : ℕ) : ℝ) ^ (N + 1))⁻¹ := key N hN
        _ ≤ 6 * N * ∑' k : ℕ, (((N + 1 + k : ℕ) : ℝ) ^ (N + 1 + k))⁻¹ := by
            gcongr

  obtain ⟨N₁, hN₁⟩ := h (fun N => ((N : ℂ) ^ N)⁻¹) (fun N => (N : ℂ)) c1 c2 c3
  have := hN₁ N₁ le_rfl
  have hne : ((N₁ : ℂ) ^ N₁) ≠ 0 := by
    have : (((N₁ ^ N₁ : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (Nat.pow_self_pos).ne'
    simpa using this
  exact hne (inv_eq_zero.1 this)