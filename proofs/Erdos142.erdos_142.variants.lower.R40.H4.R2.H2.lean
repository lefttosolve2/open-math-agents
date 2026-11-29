import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R2

-- Step Erdos142.erdos_142.variants.lower.R40.H4.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R40.H4.R2
-- Credit: @tarnhold

/-! Bounded densities cannot sustain repeated fourfold increments under halving of the scale index. -/

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2.H2 := by
  intro f hf hinc δ hδ
  obtain ⟨J0, hJ0⟩ := eventually_atTop.mp (hinc δ hδ)
  let J1 : ℕ := max 2 J0
  have hJ1_ge2 : 2 ≤ J1 := le_max_left 2 J0
  have hJ1_ge0 : J0 ≤ J1 := le_max_right 2 J0
  obtain ⟨M, hM⟩ := exists_nat_gt (3 * (J1 : ℝ) / δ)
  let J2 : ℕ := J1 * 2 ^ M
  filter_upwards [eventually_ge_atTop J2] with j hj
  by_contra! hgt
  have hiter : ∀ m : ℕ, m ≤ M →
      δ < ((j / 2 ^ m : ℕ) : ℝ) * f (j / 2 ^ m) ∧ (4 : ℝ) ^ m * f j ≤ f (j / 2 ^ m) := by
    intro m hm
    induction m with
    | zero =>
      simp only [pow_zero, Nat.div_one, one_mul]
      exact ⟨hgt, le_rfl⟩
    | succ m ih =>
      obtain ⟨hprev_gt, hprev_f⟩ := ih (Nat.le_of_succ_le hm)
      have hpow_le : 2 ^ m * J1 ≤ j := by
        calc
          2 ^ m * J1 = J1 * 2 ^ m := mul_comm _ _
          _ ≤ J1 * 2 ^ M := Nat.mul_le_mul_left J1 (Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le hm))
          _ ≤ j := hj
      have hjm_ge_J1 : J1 ≤ j / 2 ^ m :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos m)).mpr (by rw [mul_comm]; exact hpow_le)
      have hstep : 4 * f (j / 2 ^ m) ≤ f (j / 2 ^ m / 2) :=
        hJ0 (j / 2 ^ m) (hJ1_ge0.trans hjm_ge_J1) hprev_gt
      have hdiv_eq : j / 2 ^ m / 2 = j / 2 ^ (m + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hdiv_eq] at hstep
      have hjm_ge2 : 2 ≤ j / 2 ^ m := hJ1_ge2.trans hjm_ge_J1
      have hhalf_ineq : j / 2 ^ m ≤ 4 * (j / 2 ^ (m + 1)) := by
        rw [← hdiv_eq]
        omega
      have hhalf_real : ((j / 2 ^ m : ℕ) : ℝ) ≤ 4 * ((j / 2 ^ (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast hhalf_ineq
      have hf_nn : 0 ≤ f (j / 2 ^ m) := (hf _).1
      constructor
      · calc
          δ < ((j / 2 ^ m : ℕ) : ℝ) * f (j / 2 ^ m) := hprev_gt
          _ ≤ (4 * ((j / 2 ^ (m + 1) : ℕ) : ℝ)) * f (j / 2 ^ m) :=
            mul_le_mul_of_nonneg_right hhalf_real hf_nn
          _ = ((j / 2 ^ (m + 1) : ℕ) : ℝ) * (4 * f (j / 2 ^ m)) := by ring
          _ ≤ ((j / 2 ^ (m + 1) : ℕ) : ℝ) * f (j / 2 ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      · calc
          (4 : ℝ) ^ (m + 1) * f j = 4 * ((4 : ℝ) ^ m * f j) := by rw [pow_succ]; ring
          _ ≤ 4 * f (j / 2 ^ m) := mul_le_mul_of_nonneg_left hprev_f (by norm_num)
          _ ≤ f (j / 2 ^ (m + 1)) := hstep
  let m := Nat.log 2 (j / J1)
  have hq_pos : 1 ≤ j / J1 := by
    have hJ1_pos : 0 < J1 := by omega
    have hle : 1 * J1 ≤ j := by
      have : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      calc
        1 * J1 = J1 * 1 := by ring
        _ ≤ J1 * 2 ^ M := Nat.mul_le_mul_left J1 this
        _ ≤ j := hj
    exact (Nat.le_div_iff_mul_le hJ1_pos).mpr hle
  have hm_ge_M : M ≤ m := by
    dsimp [m]
    apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.le_div_iff_mul_le (by omega : 0 < J1)).mpr (by rw [mul_comm]; exact hj)
  have h2m_le : 2 ^ m ≤ j / J1 := Nat.pow_log_le_self 2 (by omega)
  have hlt_2m1 : j / J1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (j / J1)
  have hiter_m : ∀ k : ℕ, k ≤ m →
      δ < ((j / 2 ^ k : ℕ) : ℝ) * f (j / 2 ^ k) ∧ (4 : ℝ) ^ k * f j ≤ f (j / 2 ^ k) := by
    intro k hk
    induction k with
    | zero =>
      simp only [pow_zero, Nat.div_one, one_mul]
      exact ⟨hgt, le_rfl⟩
    | succ k ih =>
      obtain ⟨hprev_gt, hprev_f⟩ := ih (Nat.le_of_succ_le hk)
      have hpow_le : 2 ^ k * J1 ≤ j := by
        have h1 : 2 ^ k ≤ j / J1 := (Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le hk)).trans h2m_le
        exact (Nat.le_div_iff_mul_le (by omega : 0 < J1)).mp h1
      have hjk_ge_J1 : J1 ≤ j / 2 ^ k :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by rw [mul_comm]; exact hpow_le)
      have hstep : 4 * f (j / 2 ^ k) ≤ f (j / 2 ^ k / 2) :=
        hJ0 (j / 2 ^ k) (hJ1_ge0.trans hjk_ge_J1) hprev_gt
      have hdiv_eq : j / 2 ^ k / 2 = j / 2 ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hdiv_eq] at hstep
      have hjk_ge2 : 2 ≤ j / 2 ^ k := hJ1_ge2.trans hjk_ge_J1
      have hhalf_ineq : j / 2 ^ k ≤ 4 * (j / 2 ^ (k + 1)) := by
        rw [← hdiv_eq]
        omega
      have hhalf_real : ((j / 2 ^ k : ℕ) : ℝ) ≤ 4 * ((j / 2 ^ (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hhalf_ineq
      have hf_nn : 0 ≤ f (j / 2 ^ k) := (hf _).1
      constructor
      · calc
          δ < ((j / 2 ^ k : ℕ) : ℝ) * f (j / 2 ^ k) := hprev_gt
          _ ≤ (4 * ((j / 2 ^ (k + 1) : ℕ) : ℝ)) * f (j / 2 ^ k) :=
            mul_le_mul_of_nonneg_right hhalf_real hf_nn
          _ = ((j / 2 ^ (k + 1) : ℕ) : ℝ) * (4 * f (j / 2 ^ k)) := by ring
          _ ≤ ((j / 2 ^ (k + 1) : ℕ) : ℝ) * f (j / 2 ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      · calc
          (4 : ℝ) ^ (k + 1) * f j = 4 * ((4 : ℝ) ^ k * f j) := by rw [pow_succ]; ring
          _ ≤ 4 * f (j / 2 ^ k) := mul_le_mul_of_nonneg_left hprev_f (by norm_num)
          _ ≤ f (j / 2 ^ (k + 1)) := hstep
  have hf_bound : (4 : ℝ) ^ m * f j ≤ 1 :=
    (hiter_m m le_rfl).2.trans (hf (j / 2 ^ m)).2
  have hj_lt : j < 3 * J1 * 2 ^ m := by
    have hdiv_mod := Nat.div_add_mod j J1
    have hmod_lt : j % J1 < J1 := Nat.mod_lt j (by omega)
    have hmul : J1 * (j / J1) < J1 * 2 ^ (m + 1) := Nat.mul_lt_mul_of_pos_left hlt_2m1 (by omega)
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    nlinarith
  have hj_real : (j : ℝ) ≤ 3 * (J1 : ℝ) * (2 : ℝ) ^ m := by
    exact_mod_cast hj_lt.le
  have h2m_gt : 3 * (J1 : ℝ) / δ < (2 : ℝ) ^ m := by
    have hM_le_2M : (M : ℝ) ≤ (2 : ℝ) ^ M := by
      exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self)
    have h2M_le_2m : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm_ge_M)
    linarith
  have h3J_lt : 3 * (J1 : ℝ) < δ * (2 : ℝ) ^ m := by
    have := (div_lt_iff₀ hδ).mp h2m_gt
    linarith
  have hfj_nn : 0 ≤ f j := (hf j).1
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h4m_eq : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
    rw [← mul_pow]; norm_num
  have hcontra : (j : ℝ) * f j ≤ δ := by
    have h1 : (j : ℝ) * f j ≤ 3 * (J1 : ℝ) * (2 : ℝ) ^ m * f j :=
      mul_le_mul_of_nonneg_right hj_real hfj_nn
    have h2 : 3 * (J1 : ℝ) * ((2 : ℝ) ^ m * f j) ≤ δ * (2 : ℝ) ^ m * ((2 : ℝ) ^ m * f j) :=
      mul_le_mul_of_nonneg_right h3J_lt.le (mul_nonneg h2m_pos.le hfj_nn)
    have h3 : δ * (2 : ℝ) ^ m * ((2 : ℝ) ^ m * f j) = δ * ((4 : ℝ) ^ m * f j) := by
      rw [h4m_eq]; ring
    have h4 : δ * ((4 : ℝ) ^ m * f j) ≤ δ * 1 := mul_le_mul_of_nonneg_left hf_bound hδ.le
    linarith
  linarith
