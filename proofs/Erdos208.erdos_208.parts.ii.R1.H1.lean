import OMAReductions.R_Erdos208_erdos_208_parts_ii_R1

-- Step Erdos208.erdos_208.parts.ii.R1.H1
-- Credit: @xor2k

open Filter Real Erdos208.erdos208

private lemma infinite_squarefree : {n : ℕ | Squarefree n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (N + 1)
  exact ⟨p, hp_prime.squarefree, by omega⟩

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_ii_R1.H1 := by
  intro h
  have hinf : {n : ℕ | Squarefree n}.Infinite := infinite_squarefree
  have hs_mono : StrictMono s := Nat.nth_strictMono hinf
  have hs_le_of_gt : ∀ n y : ℕ, s n < y → Squarefree y → s (n + 1) ≤ y := by
    intro n y hgt hsq
    have hcount := Nat.nth_count hsq
    have hidx : n < Nat.count Squarefree y := by
      by_contra hle
      push Not at hle
      have : s (Nat.count Squarefree y) ≤ s n := hs_mono.monotone hle
      rw [show s (Nat.count Squarefree y) = y from hcount] at this
      omega
    have hge : n + 1 ≤ Nat.count Squarefree y := hidx
    simpa [s, hcount] using hs_mono.monotone hge
  have hs_ge_n : ∀ n : ℕ, n ≤ s n := hs_mono.id_le
  -- Define the explicit excess sequence c n
  let g : ℕ → ℝ := fun n => (π ^ 2 / 6) * log (s n) / log (log (s n))
  let c : ℕ → ℝ := fun n => max 0 (((s (n + 1) - s n : ℕ) : ℝ) / g n - 1)
  have hg_pos : ∀ n : ℕ, 16 ≤ n → 0 < g n := by
    intro n hn
    have hsn : (16 : ℝ) ≤ (s n : ℝ) := by
      have := hs_ge_n n
      exact_mod_cast (by omega : 16 ≤ s n)
    have hlog_gt1 : 1 < log (s n : ℝ) := by
      have hexp : Real.exp 1 < 16 := Real.exp_one_lt_d9.trans (by norm_num)
      have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp hsn)
      rwa [Real.log_exp] at this
    have hloglog : 0 < log (log (s n : ℝ)) := Real.log_pos hlog_gt1
    have hlog_pos : 0 < log (s n : ℝ) := by linarith
    dsimp only [g]
    positivity
  refine ⟨c, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨k, hk_lt⟩ := exists_nat_gt (1 / ε)
    have hk_pos : 1 ≤ k := by
      have hpos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk_lt
      exact Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < k)
    obtain ⟨N, hN⟩ := h k hk_pos
    filter_upwards [eventually_ge_atTop (max N 16)] with n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
    have hsn_ge : N ≤ s n := le_trans hnN (hs_ge_n n)
    obtain ⟨y, hy_gt, hy_sq, hy_bd⟩ := hN (s n) hsn_ge
    have hsn1_le : s (n + 1) ≤ y := hs_le_of_gt n y hy_gt hy_sq
    have hdiff_le : s (n + 1) - s n ≤ y - s n := Nat.sub_le_sub_right hsn1_le (s n)
    have hdiffR : ((s (n + 1) - s n : ℕ) : ℝ) ≤ (1 + 1 / (k : ℝ)) * g n := by
      have h1 : ((s (n + 1) - s n : ℕ) : ℝ) ≤ ((y - s n : ℕ) : ℝ) := by exact_mod_cast hdiff_le
      have h2 : (1 + 1 / (k : ℝ)) * (π ^ 2 / 6) * log (s n : ℝ) / log (log (s n : ℝ)) =
          (1 + 1 / (k : ℝ)) * g n := by dsimp only [g]; ring
      exact h1.trans (h2 ▸ hy_bd)
    have hgn : 0 < g n := hg_pos n hn16
    have hdiv_le : ((s (n + 1) - s n : ℕ) : ℝ) / g n ≤ 1 + 1 / (k : ℝ) :=
      (div_le_iff₀ hgn).mpr hdiffR
    have hc_nn : 0 ≤ c n := le_max_left _ _
    have hc_le : c n ≤ 1 / (k : ℝ) := max_le (by positivity) (by linarith)
    have hkinv : 1 / (k : ℝ) < ε := by
      rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < k))]
      have := (div_lt_iff₀ hε).mp hk_lt
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hc_nn, Pi.one_apply, Real.norm_eq_abs, abs_of_pos one_pos, mul_one]
    exact hc_le.trans (le_of_lt hkinv)
  · filter_upwards [eventually_ge_atTop 16] with n hn
    have hgn : 0 < g n := hg_pos n hn
    have hle_c : ((s (n + 1) - s n : ℕ) : ℝ) / g n - 1 ≤ c n := le_max_right _ _
    have h1 : ((s (n + 1) - s n : ℕ) : ℝ) ≤ (1 + c n) * g n := by
      have := (div_le_iff₀ hgn).mp (by linarith : ((s (n + 1) - s n : ℕ) : ℝ) / g n ≤ 1 + c n)
      exact this
    have hsn_le : s n ≤ s (n + 1) := le_of_lt (hs_mono (Nat.lt_succ_self n))
    have hsub : ((s (n + 1) - s n : ℕ) : ℝ) = (s (n + 1) : ℝ) - (s n : ℝ) := Nat.cast_sub hsn_le
    rw [← hsub]
    have h2 : (1 + c n) * g n = (1 + c n) * (π ^ 2 / 6) * log (s n : ℝ) / log (log (s n : ℝ)) := by
      dsimp only [g]; ring
    exact h2 ▸ h1
