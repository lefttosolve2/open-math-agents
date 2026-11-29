import OMAReductions.R_Erdos950_erdos_950_parts_iii_R1

/-! Proof of H1 for Erdos950.erdos_950.parts.iii.R1. -/

open Filter Asymptotics

private lemma f_eq_shift_sum (n : ℕ) :
    Erdos950.f n =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℝ) / (d : ℝ) := by
  unfold Erdos950.f
  symm
  refine Finset.sum_nbij (fun d => n - d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hd ⊢
    exact ⟨by omega, Nat.prime_iff.mp hd.2⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hd₁ hd₂
    dsimp only at heq
    omega
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨n - p, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, by rw [Nat.sub_sub_self (le_of_lt hp.1)]; exact Nat.prime_iff.mpr hp.2⟩
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    have hsub : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub hd.1.2
    rw [hsub]
    ring

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_iii_R1.H1 := by
  intro h2
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (max (4 / ε) 1)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
    have : 1 < m := by exact_mod_cast this
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨N₀, hN₀⟩ := h2 m hm1
  refine Filter.eventually_atTop.mpr ⟨max N₀ 16, fun n hn => ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  let L := Nat.log 2 n
  have hL4 : 4 ≤ L := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  let LL := Nat.log 2 L
  have hLL2 : 2 ≤ LL := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  have hpow_n : (2 : ℝ) ^ L ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlogn_ge : (L : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L) hpow_n
    rwa [Real.log_pow] at h1
  have hpow_L : (2 : ℝ) ^ LL ≤ (L : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlogn_ge2 : (2 : ℝ) ^ (LL - 1) ≤ Real.log (n : ℝ) := by
    have h2pow : (2 : ℝ) ^ LL = (2 : ℝ) ^ (LL - 1) * 2 := by
      have : LL = (LL - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    nlinarith
  have hll_ge : ((LL - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Real.log (n : ℝ)) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (LL - 1)) hlogn_ge2
    rwa [Real.log_pow] at h1
  have hLL_le_4ll : (LL : ℝ) ≤ 4 * Real.log (Real.log (n : ℝ)) := by
    have hLL_2sub : (LL : ℝ) ≤ 2 * ((LL - 1 : ℕ) : ℝ) := by
      have : LL ≤ 2 * (LL - 1) := by omega
      exact_mod_cast this
    have hll_nn : 0 ≤ ((LL - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hq := hN₀ n hnN₀
  have hr : (m : ℝ) * Erdos950.f n ≤ (LL : ℝ) := by
    rw [f_eq_shift_sum n]
    have hcast : (((m : ℚ) * (∑ d ∈ (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℚ) / (d : ℚ)) : ℚ) : ℝ) ≤
        ((LL : ℚ) : ℝ) := by exact_mod_cast hq
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, Rat.cast_div, Rat.cast_one] using hcast
  have hf_nn : 0 ≤ Erdos950.f n := by
    rw [f_eq_shift_sum n]
    exact Finset.sum_nonneg fun d _ => by positivity
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) LL]
  rw [Real.norm_of_nonneg hf_nn, Real.norm_of_nonneg hll_nn]
  have h4m : 4 / (m : ℝ) ≤ ε := by
    have h1 : 4 / ε < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    have h2 := (div_lt_iff₀ hε).mp h1
    rw [div_le_iff₀ hm_pos]
    linarith
  have h1 : (m : ℝ) * Erdos950.f n ≤ 4 * Real.log (Real.log (n : ℝ)) := le_trans hr hLL_le_4ll
  have h2' : Erdos950.f n ≤ (4 / (m : ℝ)) * Real.log (Real.log (n : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
    linarith
  exact le_trans h2' (mul_le_mul_of_nonneg_right h4m hll_nn)
