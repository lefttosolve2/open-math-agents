import OMAStatements.S_mo_415141

open PowerSeries Filter Finset OMA.S_mo_415141
open scoped Topology

namespace OMA.S_mo_415141_Proof

private lemma coeff_summand_eq_term {n k : ℕ} (hk : k ≤ n) :
    coeff n (summand k) = term n k := by
  unfold summand term
  rw [coeff_C_mul, coeff_X_pow_mul', if_pos hk, coeff_rescale,
      invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, Nat.add_sub_cancel' hk]
  ring

private lemma coefficient_eq_sum_term (n : ℕ) :
    coefficient n = ∑ k ∈ Finset.Icc 1 n, term n k := by
  unfold coefficient
  refine Finset.sum_congr rfl fun k hk => ?_
  exact coeff_summand_eq_term (Finset.mem_Icc.mp hk).2

private lemma term_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : 0 < term n k := by
  unfold term
  have hc : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hq : (0 : ℝ) < ((2 : ℝ)⁻¹ ^ k) ^ k := by positivity
  have h1q : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ k := by
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hk1
    linarith [show (2 : ℝ)⁻¹ ^ 1 = 1 / 2 by norm_num]
  have hpow2 : (0 : ℝ) < (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k) := pow_pos h1q _
  exact mul_pos (mul_pos hc hq) hpow2

private lemma cutoff_spec {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ cutoff n ∧ cutoff n * 2 ^ cutoff n ≤ n ∧
      n < (cutoff n + 1) * 2 ^ (cutoff n + 1) := by
  have h1 : 1 * 2 ^ 1 ≤ n := by omega
  have hle1 : 1 ≤ cutoff n := Nat.le_findGreatest (by omega) h1
  have hsat : cutoff n * 2 ^ cutoff n ≤ n :=
    Nat.findGreatest_spec (P := fun k => k * 2 ^ k ≤ n) (m := 1) (by omega) h1
  have hlt : n < (cutoff n + 1) * 2 ^ (cutoff n + 1) := by
    by_contra hge
    push Not at hge
    have hpow : cutoff n + 1 ≤ n := by
      have h2 : 1 ≤ 2 ^ (cutoff n + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hmax : cutoff n + 1 ≤ cutoff n :=
      Nat.le_findGreatest (P := fun k => k * 2 ^ k ≤ n) hpow hge
    omega
  exact ⟨hle1, hsat, hlt⟩

private lemma tendsto_cutoff : Tendsto cutoff atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨max 2 (B * 2 ^ B), fun n hn => ?_⟩
  have hB : B * 2 ^ B ≤ n := le_trans (le_max_right _ _) hn
  have hBn : B ≤ n := by
    have h2 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by omega)
    nlinarith
  exact Nat.le_findGreatest hBn hB

private lemma exp_bound_e_gt_two : (2 : ℝ) / Real.exp 1 < 3 / 4 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [div_lt_iff₀ hpos]
  linarith

private lemma exp_four_sevenths_lt : Real.exp (4 / 7 : ℝ) / 2 < 9 / 10 := by
  have h1 : Real.exp (4 / 7 : ℝ) < (9 / 5 : ℝ) := by
    have hpow : (Real.exp (4 / 7 : ℝ)) ^ 7 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have he4 : Real.exp 4 < (9 / 5 : ℝ) ^ 7 := by
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      have hle : (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
      norm_num at hle ⊢
      linarith
    by_contra hge
    push Not at hge
    have hle7 : (9 / 5 : ℝ) ^ 7 ≤ (Real.exp (4 / 7 : ℝ)) ^ 7 :=
      pow_le_pow_left₀ (by norm_num) hge 7
    rw [hpow] at hle7
    linarith
  linarith

private lemma left_ratio_bound {n k : ℕ} (ht : 6 ≤ cutoff n) (hk1 : 2 ≤ k) (hkt : k ≤ cutoff n) :
    term n (k - 1) ≤ Real.exp 1 * (3 / 4 : ℝ) ^ cutoff n * term n k := by
  set t := cutoff n
  have hn2 : 2 ≤ n := by
    have hpow : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by omega)
    have : 1 ≤ t := by omega
    by_contra hlt
    have hn_le : n ≤ 1 := by omega
    have hcut : cutoff n ≤ n := Nat.findGreatest_le n
    omega
  obtain ⟨_, hsat, _⟩ := cutoff_spec hn2
  have hkn : k ≤ n := by
    have h2 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hpos_tk : 0 < term n k := term_pos (by omega) hkn
  have hq_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have h1q_pos : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ k := by
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [show (2 : ℝ)⁻¹ ^ 1 = 1 / 2 by norm_num]
  have h1q_prev_nn : (0 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ ^ (k - 1) := by
    have hpow : (2 : ℝ)⁻¹ ^ (k - 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [show (2 : ℝ)⁻¹ ^ 1 = 1 / 2 by norm_num]
  have hchoose_eq : ((n.choose (k - 1) : ℝ) / (n.choose k : ℝ)) =
      (k : ℝ) / ((n - k + 1 : ℕ) : ℝ) := by
    have h1 : n.choose k * k = n.choose (k - 1) * (n - k + 1) := by
      have hsucc := Nat.choose_succ_right_eq n (k - 1)
      have hk_eq : k - 1 + 1 = k := by omega
      have hsub : n - (k - 1) = n - k + 1 := by omega
      rw [hk_eq, hsub] at hsucc
      linarith
    have h1R : (n.choose k : ℝ) * (k : ℝ) = (n.choose (k - 1) : ℝ) * ((n - k + 1 : ℕ) : ℝ) := by
      exact_mod_cast h1
    have hc_ne : (n.choose k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos hkn))
    have hden_ne : ((n - k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hc_ne hden_ne]
    linarith
  have hq_ratio : (((2 : ℝ)⁻¹ ^ (k - 1)) ^ (k - 1)) / (((2 : ℝ)⁻¹ ^ k) ^ k) =
      (2 : ℝ) ^ (2 * k - 1) := by
    rw [← pow_mul, ← pow_mul, inv_pow, inv_pow, div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
    rw [div_eq_iff (by positivity), ← pow_add]
    congr 1
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega
  have h1q_step : (1 - (2 : ℝ)⁻¹ ^ (k - 1)) ^ (n - (k - 1)) / (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k) ≤
      Real.exp (-(((n - k : ℕ) : ℝ) / (2 : ℝ) ^ k)) := by
    have hsub_eq : n - (k - 1) = (n - k) + 1 := by omega
    rw [hsub_eq, pow_succ, mul_div_right_comm, ← div_pow]
    have hle1 : 1 - (2 : ℝ)⁻¹ ^ (k - 1) ≤ 1 := by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k - 1) by positivity]
    have hbase : (1 - (2 : ℝ)⁻¹ ^ (k - 1)) / (1 - (2 : ℝ)⁻¹ ^ k) ≤ 1 - (2 : ℝ)⁻¹ ^ k := by
      rw [div_le_iff₀ h1q_pos]
      have h2k : (2 : ℝ)⁻¹ ^ (k - 1) = 2 * (2 : ℝ)⁻¹ ^ k := by
        conv_lhs => rw [show k - 1 = k - 1 from rfl]
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, pow_succ]
        ring
      rw [h2k]
      nlinarith [sq_nonneg ((2 : ℝ)⁻¹ ^ k)]
    have hbase_nn : 0 ≤ (1 - (2 : ℝ)⁻¹ ^ (k - 1)) / (1 - (2 : ℝ)⁻¹ ^ k) :=
      div_nonneg h1q_prev_nn (le_of_lt h1q_pos)
    have hpow_le : ((1 - (2 : ℝ)⁻¹ ^ (k - 1)) / (1 - (2 : ℝ)⁻¹ ^ k)) ^ (n - k) ≤
        (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k) :=
      pow_le_pow_left₀ hbase_nn hbase (n - k)
    have hexp_base : 1 - (2 : ℝ)⁻¹ ^ k ≤ Real.exp (-((2 : ℝ)⁻¹ ^ k)) := by
      have h := Real.add_one_le_exp (-((2 : ℝ)⁻¹ ^ k))
      linarith
    have hexp_pow : (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k) ≤ (Real.exp (-((2 : ℝ)⁻¹ ^ k))) ^ (n - k) :=
      pow_le_pow_left₀ (le_of_lt h1q_pos) hexp_base (n - k)
    have hexp_eq : (Real.exp (-((2 : ℝ)⁻¹ ^ k))) ^ (n - k) =
        Real.exp (-(((n - k : ℕ) : ℝ) / (2 : ℝ) ^ k)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      rw [inv_pow, div_eq_mul_inv]
      ring
    calc
      ((1 - (2 : ℝ)⁻¹ ^ (k - 1)) / (1 - (2 : ℝ)⁻¹ ^ k)) ^ (n - k) * (1 - (2 : ℝ)⁻¹ ^ (k - 1))
          ≤ ((1 - (2 : ℝ)⁻¹ ^ (k - 1)) / (1 - (2 : ℝ)⁻¹ ^ k)) ^ (n - k) * 1 :=
            mul_le_mul_of_nonneg_left hle1 (pow_nonneg hbase_nn _)
      _ = ((1 - (2 : ℝ)⁻¹ ^ (k - 1)) / (1 - (2 : ℝ)⁻¹ ^ k)) ^ (n - k) := mul_one _
      _ ≤ (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k) := hpow_le
      _ ≤ (Real.exp (-((2 : ℝ)⁻¹ ^ k))) ^ (n - k) := hexp_pow
      _ = Real.exp (-(((n - k : ℕ) : ℝ) / (2 : ℝ) ^ k)) := hexp_eq
  have hpoly : (k : ℝ) / ((n - k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k - 1) ≤ (2 : ℝ) ^ t := by
    have hn_ge : (t : ℝ) * (2 : ℝ) ^ t ≤ (n : ℝ) := by exact_mod_cast hsat
    have h2t_ge : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
    have hden_ge : (k : ℝ) / 2 * (2 : ℝ) ^ t ≤ ((n - k + 1 : ℕ) : ℝ) := by
      have hk_le_t : (k : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hkt
      have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
      rw [hcast]
      have h1 : (t : ℝ) / 2 * (2 : ℝ) ^ t ≥ (t : ℝ) := by nlinarith
      nlinarith
    have hden_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by positivity
    have hfrac : (k : ℝ) / ((n - k + 1 : ℕ) : ℝ) ≤ 2 / (2 : ℝ) ^ t := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      linarith
    have hpow_le : (2 : ℝ) ^ (2 * k - 1) ≤ (2 : ℝ) ^ (2 * t - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (k : ℝ) / ((n - k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k - 1)
          ≤ (2 / (2 : ℝ) ^ t) * (2 : ℝ) ^ (2 * t - 1) :=
            mul_le_mul hfrac hpow_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ t := by
            have h1 : (2 : ℝ) * (2 : ℝ) ^ (2 * t - 1) = (2 : ℝ) ^ (2 * t) := by
              rw [← pow_succ', show 2 * t - 1 + 1 = 2 * t by omega]
            rw [div_mul_eq_mul_div, h1, div_eq_iff (by positivity), ← pow_add]
            congr 1
            omega
  have hexp_le : Real.exp (-(((n - k : ℕ) : ℝ) / (2 : ℝ) ^ k)) ≤ Real.exp (1 - (t : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hn_ge : (t : ℝ) * (2 : ℝ) ^ t ≤ (n : ℝ) := by exact_mod_cast hsat
    have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) hkt
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
    rw [hcast]
    have h1 : (t : ℝ) - 1 ≤ ((n : ℝ) - (k : ℝ)) / (2 : ℝ) ^ t := by
      rw [le_div_iff₀ (by positivity)]
      have hk_le_t : (k : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hkt
      have ht_le_2t : (t : ℝ) ≤ (2 : ℝ) ^ t := by
        have : t ≤ 2 ^ t := Nat.le_of_lt (Nat.lt_two_pow_self)
        exact_mod_cast this
      nlinarith
    have h2 : ((n : ℝ) - (k : ℝ)) / (2 : ℝ) ^ t ≤ ((n : ℝ) - (k : ℝ)) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_left (by linarith [Nat.cast_le (α := ℝ).mpr hkn]) (by positivity) h2k_le
    linarith
  have hratio : term n (k - 1) / term n k ≤ Real.exp 1 * (3 / 4 : ℝ) ^ t := by
    have hsplit : term n (k - 1) / term n k =
        ((n.choose (k - 1) : ℝ) / (n.choose k : ℝ)) *
        ((((2 : ℝ)⁻¹ ^ (k - 1)) ^ (k - 1)) / (((2 : ℝ)⁻¹ ^ k) ^ k)) *
        ((1 - (2 : ℝ)⁻¹ ^ (k - 1)) ^ (n - (k - 1)) / (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k)) := by
      unfold term
      ring
    rw [hsplit, hchoose_eq, hq_ratio]
    calc
      (k : ℝ) / ((n - k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k - 1) *
          ((1 - (2 : ℝ)⁻¹ ^ (k - 1)) ^ (n - (k - 1)) / (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k))
          ≤ (2 : ℝ) ^ t * Real.exp (1 - (t : ℝ)) := by
            refine mul_le_mul hpoly (le_trans h1q_step hexp_le) ?_ (by positivity)
            exact div_nonneg (pow_nonneg h1q_prev_nn _) (pow_nonneg (le_of_lt h1q_pos) _)
      _ = Real.exp 1 * (2 / Real.exp 1) ^ t := by
            rw [Real.exp_sub, div_pow, ← Real.exp_nat_mul, mul_one]
            ring
      _ ≤ Real.exp 1 * (3 / 4 : ℝ) ^ t := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos 1))
            exact pow_le_pow_left₀ (by positivity) (le_of_lt exp_bound_e_gt_two) t
  exact (div_le_iff₀ hpos_tk).mp hratio

private lemma right_ratio_bound {n k : ℕ} (ht : 6 ≤ cutoff n)
    (hkt : cutoff n + 1 ≤ k) (hkn : k + 1 ≤ n) :
    term n (k + 1) ≤ (Real.exp (4 / 7 : ℝ) / 2) * (9 / 10 : ℝ) ^ cutoff n * term n k := by
  set t := cutoff n
  have hn2 : 2 ≤ n := by omega
  obtain ⟨_, _, hlt⟩ := cutoff_spec hn2
  have hpos_tk : 0 < term n k := term_pos (by omega) (by omega)
  have h1q_pos : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ k := by
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [show (2 : ℝ)⁻¹ ^ 1 = 1 / 2 by norm_num]
  have h1q_next_pos : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ (k + 1) := by
    have hpow : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [show (2 : ℝ)⁻¹ ^ 1 = 1 / 2 by norm_num]
  have hchoose_eq : ((n.choose (k + 1) : ℝ) / (n.choose k : ℝ)) =
      ((n - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    have h1 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
      Nat.choose_succ_right_eq n k
    have h1R : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
      exact_mod_cast h1
    have hc_ne : (n.choose k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    have hden_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hc_ne hden_ne]
    linarith
  have hq_ratio : (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (k + 1)) / (((2 : ℝ)⁻¹ ^ k) ^ k) =
      ((2 : ℝ) ^ (2 * k + 1))⁻¹ := by
    rw [← pow_mul, ← pow_mul, inv_pow, inv_pow, div_eq_mul_inv, inv_inv]
    rw [inv_mul_eq_iff_eq_mul₀ (by positivity), eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add]
    congr 1
    ring
  have h1q_step : (1 - (2 : ℝ)⁻¹ ^ (k + 1)) ^ (n - (k + 1)) / (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k) ≤
      2 * Real.exp ((4 / 7 : ℝ) * ((t : ℝ) + 1)) := by
    have hsub_eq : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub_eq]
    rw [pow_succ (1 - (2 : ℝ)⁻¹ ^ k) (n - (k + 1)), ← div_div, ← div_pow]
    have hbase : (1 - (2 : ℝ)⁻¹ ^ (k + 1)) / (1 - (2 : ℝ)⁻¹ ^ k) ≤
        1 + (4 / 7 : ℝ) * (2 : ℝ)⁻¹ ^ k := by
      rw [div_le_iff₀ h1q_pos]
      have h2k_le : (2 : ℝ)⁻¹ ^ k ≤ 1 / 8 := by
        calc (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 3 :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ = 1 / 8 := by norm_num
      have hsucc : (2 : ℝ)⁻¹ ^ (k + 1) = (1 / 2) * (2 : ℝ)⁻¹ ^ k := by
        rw [pow_succ]; ring
      rw [hsucc]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k by positivity]
    have hbase_nn : 0 ≤ (1 - (2 : ℝ)⁻¹ ^ (k + 1)) / (1 - (2 : ℝ)⁻¹ ^ k) :=
      div_nonneg (le_of_lt h1q_next_pos) (le_of_lt h1q_pos)
    have hexp_base : 1 + (4 / 7 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ Real.exp ((4 / 7 : ℝ) * (2 : ℝ)⁻¹ ^ k) := by
      linarith [Real.add_one_le_exp ((4 / 7 : ℝ) * (2 : ℝ)⁻¹ ^ k)]
    have hpow_le : ((1 - (2 : ℝ)⁻¹ ^ (k + 1)) / (1 - (2 : ℝ)⁻¹ ^ k)) ^ (n - (k + 1)) ≤
        Real.exp (((n - (k + 1) : ℕ) : ℝ) * ((4 / 7 : ℝ) * (2 : ℝ)⁻¹ ^ k)) := by
      calc
        ((1 - (2 : ℝ)⁻¹ ^ (k + 1)) / (1 - (2 : ℝ)⁻¹ ^ k)) ^ (n - (k + 1))
            ≤ (Real.exp ((4 / 7 : ℝ) * (2 : ℝ)⁻¹ ^ k)) ^ (n - (k + 1)) :=
              pow_le_pow_left₀ hbase_nn (le_trans hbase hexp_base) _
        _ = Real.exp (((n - (k + 1) : ℕ) : ℝ) * ((4 / 7 : ℝ) * (2 : ℝ)⁻¹ ^ k)) := by
              rw [← Real.exp_nat_mul]
    have hexp_le : Real.exp (((n - (k + 1) : ℕ) : ℝ) * ((4 / 7 : ℝ) * (2 : ℝ)⁻¹ ^ k)) ≤
        Real.exp ((4 / 7 : ℝ) * ((t : ℝ) + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have hn_lt : (n : ℝ) < ((t : ℝ) + 1) * (2 : ℝ) ^ (t + 1) := by exact_mod_cast hlt
      have hnk_le : ((n - (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      have h2k_le : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (t + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hkt
      have hmul : ((n - (k + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ ((t : ℝ) + 1) := by
        calc
          ((n - (k + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k
              ≤ (n : ℝ) * (2 : ℝ)⁻¹ ^ (t + 1) :=
                mul_le_mul hnk_le h2k_le (by positivity) (Nat.cast_nonneg _)
          _ ≤ (((t : ℝ) + 1) * (2 : ℝ) ^ (t + 1)) * (2 : ℝ)⁻¹ ^ (t + 1) :=
                mul_le_mul_of_nonneg_right (le_of_lt hn_lt) (by positivity)
          _ = (t : ℝ) + 1 := by
                rw [mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
      linarith
    have hinv_le : (1 - (2 : ℝ)⁻¹ ^ k)⁻¹ ≤ 2 := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ ^ k := by
        have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith [show (2 : ℝ)⁻¹ ^ 1 = 1 / 2 by norm_num]
      rw [inv_le_comm₀ h1q_pos (by norm_num)]
      linarith
    rw [div_eq_mul_inv]
    calc
      ((1 - (2 : ℝ)⁻¹ ^ (k + 1)) / (1 - (2 : ℝ)⁻¹ ^ k)) ^ (n - (k + 1)) * (1 - (2 : ℝ)⁻¹ ^ k)⁻¹
          ≤ Real.exp ((4 / 7 : ℝ) * ((t : ℝ) + 1)) * 2 :=
            mul_le_mul (le_trans hpow_le hexp_le) hinv_le (inv_nonneg.mpr (le_of_lt h1q_pos))
              (le_of_lt (Real.exp_pos _))
      _ = 2 * Real.exp ((4 / 7 : ℝ) * ((t : ℝ) + 1)) := mul_comm _ _
  have hpoly : ((n - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * k + 1))⁻¹ ≤
      ((2 : ℝ) ^ (t + 2))⁻¹ := by
    have hn_lt : (n : ℝ) < ((t : ℝ) + 1) * (2 : ℝ) ^ (t + 1) := by exact_mod_cast hlt
    have hnk_le : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hden_ge : (t : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
      have : t + 1 ≤ k + 1 := by omega
      exact_mod_cast this
    have hfrac : ((n - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (t + 1) := by
      rw [div_le_iff₀ (by positivity)]
      calc
        ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := hnk_le
        _ ≤ ((t : ℝ) + 1) * (2 : ℝ) ^ (t + 1) := le_of_lt hn_lt
        _ ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (t + 1) :=
              mul_le_mul_of_nonneg_right hden_ge (by positivity)
        _ = (2 : ℝ) ^ (t + 1) * ((k + 1 : ℕ) : ℝ) := mul_comm _ _
    have hpow_le : ((2 : ℝ) ^ (2 * k + 1))⁻¹ ≤ ((2 : ℝ) ^ (2 * t + 3))⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      ((n - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * k + 1))⁻¹
          ≤ (2 : ℝ) ^ (t + 1) * ((2 : ℝ) ^ (2 * t + 3))⁻¹ :=
            mul_le_mul hfrac hpow_le (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (t + 2))⁻¹ := by
            have h1 : (2 : ℝ) ^ (2 * t + 3) = (2 : ℝ) ^ (t + 1) * (2 : ℝ) ^ (t + 2) := by
              rw [← pow_add]; congr 1; omega
            rw [h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hratio : term n (k + 1) / term n k ≤ (Real.exp (4 / 7 : ℝ) / 2) * (9 / 10 : ℝ) ^ t := by
    have hsplit : term n (k + 1) / term n k =
        ((n.choose (k + 1) : ℝ) / (n.choose k : ℝ)) *
        ((((2 : ℝ)⁻¹ ^ (k + 1)) ^ (k + 1)) / (((2 : ℝ)⁻¹ ^ k) ^ k)) *
        ((1 - (2 : ℝ)⁻¹ ^ (k + 1)) ^ (n - (k + 1)) / (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k)) := by
      unfold term
      ring
    rw [hsplit, hchoose_eq, hq_ratio]
    calc
      ((n - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * k + 1))⁻¹ *
          ((1 - (2 : ℝ)⁻¹ ^ (k + 1)) ^ (n - (k + 1)) / (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k))
          ≤ ((2 : ℝ) ^ (t + 2))⁻¹ * (2 * Real.exp ((4 / 7 : ℝ) * ((t : ℝ) + 1))) := by
            refine mul_le_mul hpoly h1q_step ?_ (by positivity)
            exact div_nonneg (pow_nonneg (le_of_lt h1q_next_pos) _) (pow_nonneg (le_of_lt h1q_pos) _)
      _ = (Real.exp (4 / 7 : ℝ) / 2) * (Real.exp (4 / 7 : ℝ) / 2) ^ t := by
            rw [mul_add, mul_one, Real.exp_add, div_pow, ← Real.exp_nat_mul]
            have h2t : (2 : ℝ) ^ (t + 2) = 4 * (2 : ℝ) ^ t := by
              rw [pow_add]; ring
            rw [h2t]
            field_simp [show (2 : ℝ) ^ t ≠ 0 by positivity]
            ring
      _ ≤ (Real.exp (4 / 7 : ℝ) / 2) * (9 / 10 : ℝ) ^ t := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact pow_le_pow_left₀ (by positivity) (le_of_lt exp_four_sevenths_lt) t
  exact (div_le_iff₀ hpos_tk).mp hratio

private lemma sum_geom_step {a : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    ∀ m : ℕ, (∀ j < m, a (j + 1) ≤ r * a j) → (0 ≤ a 0) →
      (∑ j ∈ Finset.range m, a (j + 1)) ≤ 2 * r * a 0 := by
  intro m
  induction m with
  | zero =>
    intro _ ha0
    simp
    exact mul_nonneg (mul_nonneg (by norm_num) hr0) ha0
  | succ m ih =>
    intro hstep ha0
    have hpow : ∀ j ≤ m + 1, a j ≤ r ^ j * a 0 := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ihj =>
        intro hj
        calc a (j + 1) ≤ r * a j := hstep j (by omega)
          _ ≤ r * (r ^ j * a 0) := mul_le_mul_of_nonneg_left (ihj (by omega)) hr0
          _ = r ^ (j + 1) * a 0 := by rw [pow_succ']; ring
    have hsum_le : ∑ j ∈ Finset.range (m + 1), a (j + 1) ≤
        (∑ j ∈ Finset.range (m + 1), r ^ (j + 1)) * a 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj => hpow (j + 1) (by rw [Finset.mem_range] at hj; omega)
    have hgeom : ∑ j ∈ Finset.range (m + 1), r ^ (j + 1) ≤ 2 * r := by
      have h1 : ∑ j ∈ Finset.range (m + 1), r ^ (j + 1) =
          r * ∑ j ∈ Finset.range (m + 1), r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      rw [h1, geom_sum_eq (by linarith)]
      have hden : 1 / 2 ≤ 1 - r := by linarith
      have hnum : 1 - r ^ (m + 1) ≤ 1 := by linarith [pow_nonneg hr0 (m + 1)]
      have hfrac : (r ^ (m + 1) - 1) / (r - 1) ≤ 2 := by
        rw [show (r ^ (m + 1) - 1) / (r - 1) = (1 - r ^ (m + 1)) / (1 - r) by
          field_simp [show (r - 1 : ℝ) ≠ 0 by linarith, show (1 - r : ℝ) ≠ 0 by linarith]; ring]
        rw [div_le_iff₀ (by linarith)]
        linarith
      nlinarith
    calc
      ∑ j ∈ Finset.range (m + 1), a (j + 1)
          ≤ (∑ j ∈ Finset.range (m + 1), r ^ (j + 1)) * a 0 := hsum_le
      _ ≤ (2 * r) * a 0 := mul_le_mul_of_nonneg_right hgeom ha0
      _ = 2 * r * a 0 := rfl

private lemma main_proof :
    Tendsto (fun n => coefficient n / (term n (cutoff n) + term n (cutoff n + 1)))
      atTop (nhds 1) := by
  have hleft_tend : Tendsto (fun n => 2 * (Real.exp 1 * (3 / 4 : ℝ) ^ cutoff n)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℕ => (3 / 4 : ℝ) ^ t) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using ((h1.comp tendsto_cutoff).const_mul (Real.exp 1)).const_mul 2
  have hright_tend : Tendsto (fun n => 2 * ((Real.exp (4 / 7 : ℝ) / 2) * (9 / 10 : ℝ) ^ cutoff n))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℕ => (9 / 10 : ℝ) ^ t) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using ((h1.comp tendsto_cutoff).const_mul (Real.exp (4 / 7 : ℝ) / 2)).const_mul 2
  have hsum_tend : Tendsto (fun n => 1 + (2 * (Real.exp 1 * (3 / 4 : ℝ) ^ cutoff n) +
      2 * ((Real.exp (4 / 7 : ℝ) / 2) * (9 / 10 : ℝ) ^ cutoff n))) atTop (nhds 1) := by
    simpa using (hleft_tend.add hright_tend).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend ?_ ?_
  · filter_upwards [tendsto_cutoff.eventually (eventually_ge_atTop 20)] with n ht
    set t := cutoff n
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have : cutoff n ≤ n := Nat.findGreatest_le n
      omega
    obtain ⟨_, hsat, _⟩ := cutoff_spec hn2
    have ht1_le_n : t + 1 ≤ n := by
      have h2t : 4 ≤ 2 ^ t := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hpos_t : 0 < term n t := term_pos (by omega) (by omega)
    have hpos_t1 : 0 < term n (t + 1) := term_pos (by omega) ht1_le_n
    have hden_pos : 0 < term n t + term n (t + 1) := add_pos hpos_t hpos_t1
    rw [le_div_iff₀ hden_pos, one_mul, coefficient_eq_sum_term]
    have hpair_sub : ({t, t + 1} : Finset ℕ) ⊆ Finset.Icc 1 n := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact Finset.mem_Icc.mpr (by omega)
    have hpair_sum : ∑ k ∈ ({t, t + 1} : Finset ℕ), term n k = term n t + term n (t + 1) :=
      Finset.sum_pair (by omega)
    rw [← hpair_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
      (fun k hk _ => le_of_lt (term_pos (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2))
  · filter_upwards [tendsto_cutoff.eventually (eventually_ge_atTop 20)] with n ht
    set t := cutoff n
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have : cutoff n ≤ n := Nat.findGreatest_le n
      omega
    obtain ⟨_, hsat, _⟩ := cutoff_spec hn2
    have ht1_le_n : t + 1 ≤ n := by
      have h2t : 4 ≤ 2 ^ t := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hpos_t : 0 < term n t := term_pos (by omega) (by omega)
    have hpos_t1 : 0 < term n (t + 1) := term_pos (by omega) ht1_le_n
    have hden_pos : 0 < term n t + term n (t + 1) := add_pos hpos_t hpos_t1
    rw [div_le_iff₀ hden_pos, coefficient_eq_sum_term]
    have hsplit : ∑ k ∈ Finset.Icc 1 n, term n k =
        (∑ k ∈ Finset.Icc 1 (t - 1), term n k) + (term n t + term n (t + 1)) +
        (∑ k ∈ Finset.Icc (t + 2) n, term n k) := by
      have h1 : Finset.Icc 1 n = Finset.Icc 1 (t + 1) ∪ Finset.Icc (t + 2) n := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd1 : Disjoint (Finset.Icc 1 (t + 1)) (Finset.Icc (t + 2) n) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2; omega
      have h2 : Finset.Icc 1 (t + 1) = Finset.Icc 1 (t - 1) ∪ {t, t + 1} := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
      have hd2 : Disjoint (Finset.Icc 1 (t - 1)) ({t, t + 1} : Finset ℕ) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hk1 hk2; omega
      rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2, Finset.sum_pair (by omega)]
    rw [hsplit]
    set rL : ℝ := Real.exp 1 * (3 / 4 : ℝ) ^ t
    set rR : ℝ := (Real.exp (4 / 7 : ℝ) / 2) * (9 / 10 : ℝ) ^ t
    have hrL_le : rL ≤ 1 / 2 := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow : (3 / 4 : ℝ) ^ t ≤ (3 / 4 : ℝ) ^ 20 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
      have hnum : (3 : ℝ) * (3 / 4 : ℝ) ^ 20 ≤ 1 / 2 := by norm_num
      have h1 : Real.exp 1 * (3 / 4 : ℝ) ^ t ≤ 3 * (3 / 4 : ℝ) ^ 20 :=
        mul_le_mul (le_of_lt he) hpow (by positivity) (by norm_num)
      exact le_trans h1 hnum
    have hrR_le : rR ≤ 1 / 2 := by
      have he : Real.exp (4 / 7 : ℝ) / 2 < 1 := lt_trans exp_four_sevenths_lt (by norm_num)
      have hpow : (9 / 10 : ℝ) ^ t ≤ (9 / 10 : ℝ) ^ 20 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
      have hnum : (1 : ℝ) * (9 / 10 : ℝ) ^ 20 ≤ 1 / 2 := by norm_num
      have h1 : (Real.exp (4 / 7 : ℝ) / 2) * (9 / 10 : ℝ) ^ t ≤ 1 * (9 / 10 : ℝ) ^ 20 :=
        mul_le_mul (le_of_lt he) hpow (by positivity) (by norm_num)
      exact le_trans h1 hnum
    have hL_sum : ∑ k ∈ Finset.Icc 1 (t - 1), term n k ≤ 2 * rL * term n t := by
      have hbij : ∑ k ∈ Finset.Icc 1 (t - 1), term n k =
          ∑ j ∈ Finset.range (t - 1), term n (t - (j + 1)) := by
        refine Finset.sum_bij (fun k _ => t - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨t - 1 - j, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
      rw [hbij]
      have hstep : ∀ j < t - 1, term n (t - (j + 1)) ≤ rL * term n (t - j) := by
        intro j hj
        have heq : t - (j + 1) = (t - j) - 1 := by omega
        rw [heq]
        exact left_ratio_bound (by omega) (by omega) (by omega)
      simpa using sum_geom_step (a := fun j => term n (t - j)) (by positivity) hrL_le (t - 1)
        hstep (le_of_lt hpos_t)
    have hR_sum : ∑ k ∈ Finset.Icc (t + 2) n, term n k ≤ 2 * rR * term n (t + 1) := by
      have hbij : ∑ k ∈ Finset.Icc (t + 2) n, term n k =
          ∑ j ∈ Finset.range (n - (t + 1)), term n ((t + 1) + (j + 1)) := by
        refine Finset.sum_bij (fun k _ => k - (t + 2)) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + (t + 2), Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
      rw [hbij]
      have hstep : ∀ j < n - (t + 1), term n ((t + 1) + (j + 1)) ≤ rR * term n ((t + 1) + j) := by
        intro j hj
        have heq : (t + 1) + (j + 1) = ((t + 1) + j) + 1 := by omega
        rw [heq]
        exact right_ratio_bound (by omega) (by omega) (by omega)
      simpa using sum_geom_step (a := fun j => term n ((t + 1) + j)) (by positivity) hrR_le
        (n - (t + 1)) hstep (le_of_lt hpos_t1)
    have hrL_nn : 0 ≤ 2 * rL := by positivity
    have hrR_nn : 0 ≤ 2 * rR := by positivity
    nlinarith

end OMA.S_mo_415141_Proof

theorem OMA.solution : type_of% @OMA.S_mo_415141.main :=
  OMA.S_mo_415141_Proof.main_proof
