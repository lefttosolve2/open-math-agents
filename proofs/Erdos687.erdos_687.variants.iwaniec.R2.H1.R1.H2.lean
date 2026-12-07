import OMAReductions.R_Erdos687_erdos_687_variants_iwaniec_R2_H1_R1

-- Step Erdos687.erdos_687.variants.iwaniec.R2.H1.R1.H2: hypothesis H2 of reduction Erdos687.erdos_687.variants.iwaniec.R2.H1.R1
-- Credit: @soccer1902

open Filter Finset
open scoped BigOperators

private noncomputable def gWeight (m : ℕ) : ℝ := 1 / ((m : ℝ) * Real.log (m : ℝ))

private lemma gWeight_antitone {m : ℕ} (hm : 2 ≤ m) :
    gWeight (m + 1) ≤ gWeight m := by
  unfold gWeight
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hle_m : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
  have hle_log : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_le_log hm_pos hle_m
  refine one_div_le_one_div_of_le (mul_pos hm_pos hlogm_pos) ?_
  exact mul_le_mul hle_m hle_log hlogm_pos.le (by positivity)

private lemma inv_mul_log_le_log_log_diff {m : ℕ} (hm : 2 ≤ m) :
    1 / (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm1_gt1 : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 1)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hlogm1_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pos hm1_gt1
  have h1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h
    have heq : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    linarith
  have h2 : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log ((m + 1 : ℕ) : ℝ) ≤
      Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hlogm_pos hlogm1_pos)
    rw [Real.log_div hlogm_pos.ne' hlogm1_pos.ne'] at h
    have heq : Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) - 1 =
        -((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log ((m + 1 : ℕ) : ℝ)) := by
      field_simp; ring
    linarith
  have h3 : 1 / (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤
      (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log ((m + 1 : ℕ) : ℝ) := by
    rw [show 1 / (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) =
        (1 / ((m + 1 : ℕ) : ℝ)) / Real.log ((m + 1 : ℕ) : ℝ) by ring]
    exact div_le_div_of_nonneg_right h1 hlogm1_pos.le
  exact h3.trans h2

private lemma primesLE_succ (n : ℕ) :
    (n + 1).primesLE = if (n + 1).Prime then insert (n + 1) n.primesLE else n.primesLE := by
  ext p
  split_ifs with hp
  · simp only [mem_insert, Nat.mem_primesLE]
    constructor
    · rintro ⟨hle, hpr⟩
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨Nat.lt_succ_iff.mp hlt, hpr⟩
    · rintro (rfl | ⟨hle, hpr⟩)
      · exact ⟨le_rfl, hp⟩
      · exact ⟨le_trans hle (Nat.le_succ n), hpr⟩
  · simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hle, hpr⟩
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact absurd hpr hp
      · exact ⟨Nat.lt_succ_iff.mp hlt, hpr⟩
    · rintro ⟨hle, hpr⟩
      exact ⟨le_trans hle (Nat.le_succ n), hpr⟩

private lemma theta_succ (n : ℕ) :
    Chebyshev.theta ((n + 1 : ℕ) : ℝ) =
      Chebyshev.theta (n : ℝ) + if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, primesLE_succ]
  split_ifs with hp
  · have hnot : n + 1 ∉ n.primesLE := by
      simp [Nat.mem_primesLE]
    rw [sum_insert hnot, add_comm]
  · simp

private lemma sum_inv_primesLE_eq (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ n.primesLE, (p : ℝ)⁻¹ =
      Chebyshev.theta (n : ℝ) * gWeight n +
        ∑ m ∈ Ico 2 n, Chebyshev.theta (m : ℝ) * (gWeight m - gWeight (m + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : (2 : ℕ).primesLE = {2} := by decide
    rw [h2, Chebyshev.theta_eq_sum_primesLE_log, h2]
    simp only [sum_singleton, Ico_self, sum_empty, add_zero, gWeight]
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
    push_cast
    field_simp [hlog2]
  | succ k hk ih =>
    rw [primesLE_succ, sum_Ico_succ_top hk, theta_succ]
    split_ifs with hp
    · have hnot : k + 1 ∉ k.primesLE := by simp [Nat.mem_primesLE]
      rw [sum_insert hnot, ih]
      have hlogk1 : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))).ne'
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hg : Real.log ((k + 1 : ℕ) : ℝ) * gWeight (k + 1) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
        unfold gWeight
        field_simp [hlogk1, hk1_ne]
      linarith
    · rw [ih]
      ring

private lemma sum_weighted_gWeight_diff_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ m ∈ Ico 2 n, (m : ℝ) * (gWeight m - gWeight (m + 1)) ≤
      (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ))) +
        (1 / Real.log (2 : ℝ) - 1 / Real.log (n : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk]
    have hstep : (k : ℝ) * (gWeight k - gWeight (k + 1)) =
        1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) +
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      unfold gWeight
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hlk_ne : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      have hlk1_ne : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))).ne'
      push_cast
      field_simp [hk_ne, hk1_ne, hlk_ne, hlk1_ne]
      ring
    have hbound := inv_mul_log_le_log_log_diff hk
    linarith

private lemma sum_inv_primesLE_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ n.primesLE, (p : ℝ)⁻¹ ≤
      Real.log 4 * (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ)) +
        1 / Real.log (2 : ℝ)) := by
  rw [sum_inv_primesLE_eq n hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hfirst : Chebyshev.theta (n : ℝ) * gWeight n ≤ Real.log 4 / Real.log (n : ℝ) := by
    have hth := Chebyshev.theta_le_log4_mul_x hn_pos.le
    have hg_nonneg : 0 ≤ gWeight n := by
      unfold gWeight; positivity
    calc Chebyshev.theta (n : ℝ) * gWeight n
        ≤ (Real.log 4 * (n : ℝ)) * gWeight n :=
          mul_le_mul_of_nonneg_right hth hg_nonneg
      _ = Real.log 4 / Real.log (n : ℝ) := by
          unfold gWeight; field_simp [hn_pos.ne', hlogn_pos.ne']
  have hsum : ∑ m ∈ Ico 2 n, Chebyshev.theta (m : ℝ) * (gWeight m - gWeight (m + 1)) ≤
      Real.log 4 * ∑ m ∈ Ico 2 n, (m : ℝ) * (gWeight m - gWeight (m + 1)) := by
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    have hm2 : 2 ≤ m := (mem_Ico.mp hm).1
    have hdiff_nonneg : 0 ≤ gWeight m - gWeight (m + 1) :=
      sub_nonneg.mpr (gWeight_antitone hm2)
    have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg m)
    calc Chebyshev.theta (m : ℝ) * (gWeight m - gWeight (m + 1))
        ≤ (Real.log 4 * (m : ℝ)) * (gWeight m - gWeight (m + 1)) :=
          mul_le_mul_of_nonneg_right hth hdiff_nonneg
      _ = Real.log 4 * ((m : ℝ) * (gWeight m - gWeight (m + 1))) := by ring
  have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have htel := sum_weighted_gWeight_diff_le n hn
  have hsum2 := hsum.trans (mul_le_mul_of_nonneg_left htel hlog4_nonneg)
  have hring : Real.log 4 / Real.log (n : ℝ) +
      Real.log 4 * (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ)) +
        (1 / Real.log (2 : ℝ) - 1 / Real.log (n : ℝ))) =
      Real.log 4 * (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ)) +
        1 / Real.log (2 : ℝ)) := by ring
  linarith

private lemma sum_inv_sub_inv_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ m ∈ Icc 2 n, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) ≤ 1 := by
  have heq : ∑ m ∈ Icc 2 n, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) = 1 - 1 / (n : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [show Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) by
            ext x; simp only [mem_insert, mem_Icc]; omega,
          sum_insert (by simp), ih]
      push_cast
      ring
  rw [heq]
  have : 0 ≤ 1 / (n : ℝ) := by positivity
  linarith

private lemma neg_log_prod_le (n : ℕ) (hn : 3 ≤ n) :
    -Real.log (∏ p ∈ n.primesLE, (1 - (p : ℝ)⁻¹)) ≤
      (3 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) + 6 := by
  have hpos_term : ∀ p ∈ n.primesLE, 0 < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hp2
    linarith
  have hlog_prod : Real.log (∏ p ∈ n.primesLE, (1 - (p : ℝ)⁻¹)) =
      ∑ p ∈ n.primesLE, Real.log (1 - (p : ℝ)⁻¹) :=
    Real.log_prod fun p hp => (hpos_term p hp).ne'
  rw [hlog_prod, ← sum_neg_distrib]
  have hterm : ∀ p ∈ n.primesLE,
      -Real.log (1 - (p : ℝ)⁻¹) ≤ (p : ℝ)⁻¹ + (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hrew : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [hp_pos.ne']
    rw [hrew, Real.log_div hp1_pos.ne' hp_pos.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos hp_pos hp1_pos)
    rw [Real.log_div hp_pos.ne' hp1_pos.ne'] at hle
    have hid : (p : ℝ) / ((p : ℝ) - 1) - 1 = (p : ℝ)⁻¹ + (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
      field_simp [hp_pos.ne', hp1_pos.ne']
      ring
    linarith
  have hsum_le : ∑ p ∈ n.primesLE, (-Real.log (1 - (p : ℝ)⁻¹)) ≤
      (∑ p ∈ n.primesLE, (p : ℝ)⁻¹) +
        ∑ p ∈ n.primesLE, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    rw [← sum_add_distrib]
    exact sum_le_sum hterm
  have hsub : n.primesLE ⊆ Icc 2 n := by
    intro p hp
    have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨hpr.two_le, hle⟩
  have htail_le : ∑ p ∈ n.primesLE, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_).trans
      (sum_inv_sub_inv_le n (by omega))
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
    have h1 : 1 / (m : ℝ) ≤ 1 / ((m : ℝ) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have hmain := sum_inv_primesLE_le n (by omega)
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog4_lt : Real.log 4 < (3 / 2 : ℝ) := by linarith
  have hloglogn_nonneg : 0 ≤ Real.log (Real.log (n : ℝ)) := by
    apply Real.log_nonneg
    have h3 : Real.exp 1 ≤ (n : ℝ) := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
  have hloglog2_ge : -(1 : ℝ) ≤ Real.log (Real.log 2) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1) (by linarith : 0 < Real.log 2))
    rw [Real.log_div (by norm_num) (by linarith), Real.log_one, zero_sub] at h1
    have hinv : 1 / Real.log 2 < 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hinv_log2 : 1 / Real.log 2 < 2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hlog4_pos : 0 < Real.log 4 := by linarith
  have hbr : Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) + 1 / Real.log 2 ≤
      Real.log (Real.log (n : ℝ)) + 3 := by linarith
  have hmul_le : Real.log 4 * (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) + 1 / Real.log 2) ≤
      (3 / 2 : ℝ) * (Real.log (Real.log (n : ℝ)) + 3) := by
    calc Real.log 4 * (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) + 1 / Real.log 2)
        ≤ Real.log 4 * (Real.log (Real.log (n : ℝ)) + 3) :=
          mul_le_mul_of_nonneg_left hbr hlog4_pos.le
      _ ≤ (3 / 2 : ℝ) * (Real.log (Real.log (n : ℝ)) + 3) :=
          mul_le_mul_of_nonneg_right hlog4_lt.le (by linarith)
  linarith

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_iwaniec_R2_H1_R1.H2 := by
  rw [OMA.R_Erdos687_erdos_687_variants_iwaniec_R2_H1_R1.H2]
  have h_lb : Tendsto (fun w : ℝ => Real.exp (-6) * Real.sqrt (Real.log w)) atTop atTop :=
    Tendsto.const_mul_atTop (Real.exp_pos (-6))
      (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  refine tendsto_atTop_mono' atTop ?_ h_lb
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with w hw
  set n : ℕ := ⌊w⌋₊
  have hn4 : 4 ≤ n := Nat.le_floor hw
  have hn3 : 3 ≤ n := by omega
  have hnw : (n : ℝ) ≤ w := Nat.floor_le (by linarith)
  have hprod_pos : 0 < ∏ p ∈ n.primesLE, (1 - (p : ℝ)⁻¹) := by
    refine prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hp2
    linarith
  have hneg := neg_log_prod_le n hn3
  have hlogw_gt1 : 1 < Real.log w := by
    have he : Real.exp 1 < w := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log w := Real.log_lt_log (Real.exp_pos 1) he
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log w :=
    Real.log_le_log (by positivity) hnw
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log w) :=
    Real.log_le_log hlogn_pos hlogn_le
  have hbound : -((3 / 2 : ℝ) * Real.log (Real.log w) + 6) ≤
      Real.log (∏ p ∈ n.primesLE, (1 - (p : ℝ)⁻¹)) := by
    linarith
  have hexp := Real.exp_le_exp.mpr hbound
  rw [Real.exp_log hprod_pos] at hexp
  have hlogw_pos : 0 < Real.log w := by linarith
  have hsq_pos : 0 < Real.sqrt (Real.log w) := Real.sqrt_pos.mpr hlogw_pos
  have hexp_eq : Real.exp (-((3 / 2 : ℝ) * Real.log (Real.log w) + 6)) =
      Real.exp (-6) / (Real.log w * Real.sqrt (Real.log w)) := by
    have hlog_lhs : Real.log (Real.log w * Real.sqrt (Real.log w)) =
        (3 / 2 : ℝ) * Real.log (Real.log w) := by
      rw [Real.log_mul hlogw_pos.ne' hsq_pos.ne', Real.log_sqrt hlogw_pos.le]
      ring
    rw [show -((3 / 2 : ℝ) * Real.log (Real.log w) + 6) =
        (-6 : ℝ) - Real.log (Real.log w * Real.sqrt (Real.log w)) by linarith,
        Real.exp_sub, Real.exp_log (mul_pos hlogw_pos hsq_pos)]
  rw [hexp_eq] at hexp
  have hmul := mul_le_mul_of_nonneg_left hexp (sq_nonneg (Real.log w))
  have hsimp : (Real.log w) ^ 2 * (Real.exp (-6) / (Real.log w * Real.sqrt (Real.log w))) =
      Real.exp (-6) * Real.sqrt (Real.log w) := by
    have hsq2 : Real.sqrt (Real.log w) * Real.sqrt (Real.log w) = Real.log w :=
      Real.mul_self_sqrt hlogw_pos.le
    field_simp [hlogw_pos.ne', hsq_pos.ne']
    nlinarith [hsq2]
  linarith
