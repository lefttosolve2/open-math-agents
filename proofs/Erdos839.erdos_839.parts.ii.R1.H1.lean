import OMAReductions.R_Erdos839_erdos_839_parts_ii_R1

/-! Proof of H1. -/

open Filter

private lemma prefix_sum_Icc (a : ℕ → ℕ) {j k : ℕ} (hjk : j < k) :
    (∑ l ∈ Finset.range j, a l) + (∑ l ∈ Finset.Icc j (k - 1), a l) =
      ∑ l ∈ Finset.range k, a l := by
  have hdisj : Disjoint (Finset.range j) (Finset.Icc j (k - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.range j ∪ Finset.Icc j (k - 1) = Finset.range k := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma strictMono_pos_ge (a : ℕ → ℕ) (h1 : ∀ n, 1 ≤ a n) (hmono : StrictMono a) :
    ∀ n, n + 1 ≤ a n := by
  intro n
  induction n with
  | zero => exact h1 0
  | succ n ih =>
    have hlt := hmono (show n < n + 1 by omega)
    omega

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_ii_R1.H1 := by
  intro h2 a hpos hmono hfree
  let S : ℕ → ℕ := fun n => ∑ l ∈ Finset.range n, a l
  have hS0 : S 0 = 0 := by simp [S]
  have hSstep : ∀ n, S (n + 1) = S n + a n := fun n => Finset.sum_range_succ a n
  have hSdiff : ∀ n, S (n + 1) - S n = a n := fun n => by rw [hSstep n]; omega
  have hSinc : ∀ n, S n < S (n + 1) := fun n => by have := hpos n; rw [hSstep n]; omega
  have hSconv : ∀ n, S (n + 1) - S n < S (n + 2) - S (n + 1) := fun n => by
    rw [hSdiff n, hSdiff (n + 1)]
    exact hmono (Nat.lt_succ_self n)
  have hSchord : ∀ i j k : ℕ, j < k → k ≤ i → S (i + 1) + S j ≠ S i + S k := by
    intro i j k hjk hki heq
    have hblk := prefix_sum_Icc a hjk
    have hne := hfree i j (k - 1) (by omega) (by omega)
    have hSn : S (i + 1) = S i + a i := hSstep i
    have hSk : S j + ∑ l ∈ Finset.Icc j (k - 1), a l = S k := hblk
    omega
  unfold Set.HasLogDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (ε * Real.log 2))
  have hm1 : 1 ≤ m := by
    have hpos_r : (0 : ℝ) < 1 / (ε * Real.log 2) := by positivity
    have : (0 : ℝ) < (m : ℝ) := lt_trans hpos_r hm
    exact_mod_cast (by exact_mod_cast this : 0 < m)
  obtain ⟨N₀, hN₀⟩ := h2 S hS0 hSinc hSconv hSchord m hm1
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left N₀ 2) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right N₀ 2) hN
  classical
  have hsum_eq :
      (∑ k ≤ N with k ∈ Set.range a, (k : ℝ)⁻¹ / Real.log N) =
      (∑ i ∈ (Finset.range (N + 1)).filter (fun i => S (i + 1) - S i ≤ N),
        (1 : ℝ) / ((S (i + 1) - S i : ℕ) : ℝ)) / Real.log N := by
    rw [← Finset.sum_div]
    congr 1
    symm
    refine Finset.sum_nbij a ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Iic] at hi ⊢
      rw [hSdiff i] at hi
      exact ⟨hi.2, ⟨i, rfl⟩⟩
    · intro i₁ _ i₂ _ heq
      exact hmono.injective heq
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic] at hk
      rcases hk.2 with ⟨i, rfl⟩
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      have hge := strictMono_pos_ge a hpos hmono i
      rw [hSdiff i]
      exact ⟨by omega, hk.1⟩
    · intro i _
      rw [hSdiff i, one_div]
  rw [hsum_eq, Real.dist_eq, sub_zero]
  have hlogN_pos : (0 : ℝ) < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hsum_nn : 0 ≤ (∑ i ∈ (Finset.range (N + 1)).filter (fun i => S (i + 1) - S i ≤ N),
      (1 : ℝ) / ((S (i + 1) - S i : ℕ) : ℝ)) / Real.log N := by
    apply div_nonneg
    · exact Finset.sum_nonneg fun i _ => by positivity
    · exact le_of_lt hlogN_pos
  rw [abs_of_nonneg hsum_nn]
  have hq := hN₀ N hNN₀
  have hr : (m : ℝ) * (∑ i ∈ (Finset.range (N + 1)).filter (fun i => S (i + 1) - S i ≤ N),
      (1 : ℝ) / ((S (i + 1) - S i : ℕ) : ℝ)) ≤ (Nat.log 2 N : ℝ) := by
    have hcast : (((m : ℚ) * (∑ i ∈ (Finset.range (N + 1)).filter (fun i => S (i + 1) - S i ≤ N),
        (1 : ℚ) / ((S (i + 1) - S i : ℕ) : ℚ)) : ℚ) : ℝ) ≤ ((Nat.log 2 N : ℚ) : ℝ) := by
      exact_mod_cast hq
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, Rat.cast_div, Rat.cast_one] using hcast
  have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlog_le : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 N)) hpow
    rwa [Real.log_pow] at h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hstep1 : (∑ i ∈ (Finset.range (N + 1)).filter (fun i => S (i + 1) - S i ≤ N),
      (1 : ℝ) / ((S (i + 1) - S i : ℕ) : ℝ)) * ((m : ℝ) * Real.log 2) ≤ Real.log N := by
    have hmul := mul_le_mul_of_nonneg_right hr (le_of_lt hlog2)
    linarith
  have hstep2 : (∑ i ∈ (Finset.range (N + 1)).filter (fun i => S (i + 1) - S i ≤ N),
      (1 : ℝ) / ((S (i + 1) - S i : ℕ) : ℝ)) / Real.log N ≤ 1 / ((m : ℝ) * Real.log 2) := by
    rw [div_le_div_iff₀ hlogN_pos (mul_pos hm_pos hlog2)]
    linarith
  have hstep3 : 1 / ((m : ℝ) * Real.log 2) < ε := by
    rw [div_lt_iff₀ (mul_pos hm_pos hlog2)]
    have h1 := (div_lt_iff₀ (mul_pos hε hlog2)).mp hm
    linarith
  exact lt_of_le_of_lt hstep2 hstep3
