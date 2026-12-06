import OMAStatements.S_mo_415141

/-!
# Asymptotics through generating functions

We prove `OMA.S_mo_415141.main`: the ratio of `coefficient n` to
`term n (cutoff n) + term n (cutoff n + 1)` converges to `1` as `n → ∞`.
First we identify `coeff n (summand k) = term n k` for `1 ≤ k ≤ n`.
Then for `t = cutoff n` large, we prove uniform exponential decay of the step
ratios `term n k / term n (k + 1) ≤ 3 * (4 / 5) ^ t` for `1 ≤ k < t` and
`term n (k + 1) / term n k ≤ (2 / 3) * (19 / 20) ^ t` for `t + 1 ≤ k < n`,
so the geometric tails outside `{t, t + 1}` are negligible compared to `term n t + term n (t + 1)`.
-/

open PowerSeries Filter Finset OMA.S_mo_415141

namespace OMA.P_mo_415141

private lemma coeff_summand_eq_term {n k : ℕ} (hkn : k ≤ n) :
    coeff n (summand k) = term n k := by
  unfold summand term
  rw [coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos hkn, coeff_rescale,
    invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, add_tsub_cancel_of_le hkn]
  ring

private lemma coefficient_eq_sum_term (n : ℕ) :
    coefficient n = ∑ k ∈ Icc 1 n, term n k := by
  unfold coefficient
  refine sum_congr rfl fun k hk => coeff_summand_eq_term (mem_Icc.mp hk).2

private lemma cutoff_spec (n : ℕ) : cutoff n * 2 ^ cutoff n ≤ n := by
  unfold cutoff
  exact Nat.findGreatest_spec (P := fun k => k * 2 ^ k ≤ n) (m := 0) (Nat.zero_le n) (by simp)

private lemma lt_cutoff_succ (n : ℕ) : n < (cutoff n + 1) * 2 ^ (cutoff n + 1) := by
  by_cases h : cutoff n + 1 ≤ n
  · unfold cutoff at h ⊢
    by_contra hle
    push Not at hle
    exact (Nat.findGreatest_eq_iff.mp rfl).2.2 (lt_add_one _) h hle
  · have hpos : 1 ≤ 2 ^ (cutoff n + 1) := Nat.one_le_pow _ _ (by decide)
    have hlt : n < cutoff n + 1 := Nat.lt_of_not_le h
    exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ hpos)

private lemma le_cutoff (T n : ℕ) (h : T * 2 ^ T ≤ n) : T ≤ cutoff n := by
  unfold cutoff
  have hTn : T ≤ n := le_trans (Nat.le_mul_of_pos_right T (Nat.one_le_pow _ _ (by decide))) h
  exact Nat.le_findGreatest hTn h

private lemma tendsto_cutoff : Tendsto cutoff atTop atTop :=
  tendsto_atTop_atTop.mpr fun T => ⟨T * 2 ^ T, fun _ hn => le_cutoff T _ hn⟩

private lemma term_nonneg (n k : ℕ) : 0 ≤ term n k := by
  unfold term
  have h1 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
  have h2 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have h3 : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ k := sub_nonneg.mpr h2
  positivity

private lemma term_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < term n k := by
  unfold term
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have h2 : (2 : ℝ)⁻¹ ^ k ≤ 1 / 2 := by
    calc (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have h3 : 0 < 1 - (2 : ℝ)⁻¹ ^ k := by linarith
  positivity

private lemma term_rel {n k : ℕ} (hkn : k < n) :
    ((k : ℝ) + 1) * (n.choose (k + 1) : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ (k + 1) =
      ((n : ℝ) - k) * ((2 : ℝ)⁻¹ ^ (2 * k + 1)) * (n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k := by
  have hch : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (n.choose k : ℝ) * ((n : ℝ) - k) := by
    have hnat : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := Nat.choose_succ_right_eq n k
    have hcast : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hkn.le] at hcast
    exact hcast
  have hpow : ((2 : ℝ)⁻¹ ^ (k + 1)) ^ (k + 1) =
      ((2 : ℝ)⁻¹ ^ (2 * k + 1)) * ((2 : ℝ)⁻¹ ^ k) ^ k := by
    simp only [← pow_mul]
    rw [← pow_add]
    congr 1
    ring
  rw [hpow]
  calc ((k : ℝ) + 1) * (n.choose (k + 1) : ℝ) * (((2 : ℝ)⁻¹ ^ (2 * k + 1)) * ((2 : ℝ)⁻¹ ^ k) ^ k)
      = ((n.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) *
          ((2 : ℝ)⁻¹ ^ (2 * k + 1)) * ((2 : ℝ)⁻¹ ^ k) ^ k := by ring
    _ = ((n.choose k : ℝ) * ((n : ℝ) - k)) *
          ((2 : ℝ)⁻¹ ^ (2 * k + 1)) * ((2 : ℝ)⁻¹ ^ k) ^ k := by rw [hch]
    _ = ((n : ℝ) - k) * ((2 : ℝ)⁻¹ ^ (2 * k + 1)) * (n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k := by ring

private lemma down_ratio {n k : ℕ} (ht : 5 ≤ cutoff n) (hk1 : 1 ≤ k) (hkt : k + 1 ≤ cutoff n) :
    term n k ≤ (3 * (4 / 5 : ℝ) ^ cutoff n) * term n (k + 1) := by
  set t := cutoff n
  have htn : t * 2 ^ t ≤ n := cutoff_spec n
  have ht_le_pow : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
  have hkn : k + 1 ≤ n := by
    have h2 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
    exact le_trans hkt (le_trans (Nat.le_mul_of_pos_right t h2) htn)
  have hlt : k < n := by omega
  set m : ℕ := n - (k + 1)
  have hnk : n - k = m + 1 := by omega
  set x : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 1 / 4 := by
    calc x ≤ (2 : ℝ)⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have h2x : (2 : ℝ)⁻¹ ^ k = 2 * x := by
    dsimp [x]
    rw [pow_succ']
    ring
  have hbase : 1 - 2 * x ≤ (1 - x) * Real.exp (-x) := by
    have hsq : 1 - 2 * x ≤ (1 - x) * (1 - x) := by nlinarith [sq_nonneg x]
    have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hmul : (1 - x) * (1 - x) ≤ (1 - x) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_left hexp (by linarith)
    exact le_trans hsq hmul
  have hpow_base : (1 - 2 * x) ^ m ≤ (1 - x) ^ m * Real.exp (-((m : ℝ) * x)) := by
    have hp := pow_le_pow_left₀ (by linarith) hbase m
    rw [mul_pow, ← Real.exp_nat_mul] at hp
    simpa [mul_neg] using hp
  have hmx : (t : ℝ) - 1 ≤ (m : ℝ) * x := by
    have hm_nat : (t - 1) * 2 ^ t ≤ m := by
      have h1 : t * 2 ^ t - t ≤ m := by omega
      have h2 : (t - 1) * 2 ^ t = t * 2 ^ t - 2 ^ t := Nat.sub_one_mul t (2 ^ t)
      have h3 : t * 2 ^ t - 2 ^ t ≤ t * 2 ^ t - t := Nat.sub_le_sub_left ht_le_pow (t * 2 ^ t)
      omega
    have hm_real : ((t : ℝ) - 1) * (2 : ℝ) ^ t ≤ m := by
      have hcast : (((t - 1) * 2 ^ t : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_nat
      push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at hcast
      exact hcast
    have hx_lower : (2 : ℝ)⁻¹ ^ t ≤ x := by
      dsimp [x]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hkt
    calc (t : ℝ) - 1 = ((t : ℝ) - 1) * (2 : ℝ) ^ t * (2 : ℝ)⁻¹ ^ t := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
      _ ≤ (m : ℝ) * (2 : ℝ)⁻¹ ^ t := mul_le_mul_of_nonneg_right hm_real (by positivity)
      _ ≤ (m : ℝ) * x := mul_le_mul_of_nonneg_left hx_lower (by positivity)
  have hexp_bound : Real.exp (-((m : ℝ) * x)) ≤ Real.exp 1 * (Real.exp 1)⁻¹ ^ t := by
    have h1 : Real.exp (-((m : ℝ) * x)) ≤ Real.exp (1 - (t : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (1 - (t : ℝ)) = Real.exp 1 * (Real.exp 1)⁻¹ ^ t := by
      have ht_mul : (t : ℝ) = (t : ℕ) * 1 := by simp
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
      conv_lhs => rhs; rw [ht_mul, Real.exp_nat_mul]
      rw [inv_pow]
    exact h1.trans_eq h2
  have h1x_nonneg : 0 ≤ 1 - x := by linarith
  have h12x_nonneg : 0 ≤ 1 - 2 * x := by linarith
  have h12x_pow : (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k) ≤
      (1 - x) ^ m * (Real.exp 1 * (Real.exp 1)⁻¹ ^ t) := by
    rw [h2x, hnk, pow_succ]
    have h0 : 0 ≤ (1 - 2 * x) ^ m := pow_nonneg h12x_nonneg m
    have h_extra : (1 - 2 * x) ^ m * (1 - 2 * x) ≤ (1 - 2 * x) ^ m := by nlinarith
    exact h_extra.trans (hpow_base.trans (mul_le_mul_of_nonneg_left hexp_bound (pow_nonneg h1x_nonneg m)))
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hlt
    linarith
  have hcomb : ((n : ℝ) - k) * term n k ≤
      ((k : ℝ) + 1) * (2 : ℝ) ^ (2 * k + 1) * (Real.exp 1 * (Real.exp 1)⁻¹ ^ t) * term n (k + 1) := by
    have hch_rel := term_rel hlt
    have h2k : (2 : ℝ) ^ (2 * k + 1) * ((2 : ℝ)⁻¹ ^ (2 * k + 1)) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    have hstep1 : ((n : ℝ) - k) * ((n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k) =
        ((k : ℝ) + 1) * (2 : ℝ) ^ (2 * k + 1) * ((n.choose (k + 1) : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ (k + 1)) := by
      have hmid : (2 : ℝ) ^ (2 * k + 1) * (((n : ℝ) - k) * ((2 : ℝ)⁻¹ ^ (2 * k + 1)) * (n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k) =
          ((n : ℝ) - k) * ((n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k) := by
        calc (2 : ℝ) ^ (2 * k + 1) * (((n : ℝ) - k) * ((2 : ℝ)⁻¹ ^ (2 * k + 1)) * (n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k)
            = ((2 : ℝ) ^ (2 * k + 1) * (2 : ℝ)⁻¹ ^ (2 * k + 1)) * (((n : ℝ) - k) * (n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k) := by ring
          _ = ((n : ℝ) - k) * ((n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k) := by rw [h2k]; ring
      rw [← hmid, ← hch_rel]
      ring
    have h_lhs : ((n : ℝ) - k) * term n k =
        (((n : ℝ) - k) * ((n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k)) * (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k) := by
      unfold term; ring
    have h_rhs : ((k : ℝ) + 1) * (2 : ℝ) ^ (2 * k + 1) * (Real.exp 1 * (Real.exp 1)⁻¹ ^ t) * term n (k + 1) =
        ((k : ℝ) + 1) * (2 : ℝ) ^ (2 * k + 1) * (Real.exp 1 * (Real.exp 1)⁻¹ ^ t) *
          ((n.choose (k + 1) : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ (k + 1) * (1 - x) ^ m) := by
      unfold term; rfl
    rw [h_lhs, hstep1, h_rhs]
    have h_nonneg : 0 ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (2 * k + 1) *
        ((n.choose (k + 1) : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ (k + 1)) := by positivity
    calc (((k : ℝ) + 1) * (2 : ℝ) ^ (2 * k + 1) *
            ((n.choose (k + 1) : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ (k + 1))) * (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k)
        ≤ (((k : ℝ) + 1) * (2 : ℝ) ^ (2 * k + 1) *
            ((n.choose (k + 1) : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ (k + 1))) *
            ((1 - x) ^ m * (Real.exp 1 * (Real.exp 1)⁻¹ ^ t)) :=
          mul_le_mul_of_nonneg_left h12x_pow h_nonneg
      _ = ((k : ℝ) + 1) * (2 : ℝ) ^ (2 * k + 1) * (Real.exp 1 * (Real.exp 1)⁻¹ ^ t) *
            ((n.choose (k + 1) : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ (k + 1) * (1 - x) ^ m) := by ring
  have hpre : ((k : ℝ) + 1) * (2 : ℝ) ^ (2 * k + 1) ≤ (2 : ℝ) ^ t * ((n : ℝ) - k) := by
    have hk_le : (k : ℝ) + 1 ≤ t := by exact_mod_cast hkt
    have h2_le : (2 : ℝ) ^ (2 * k + 1) ≤ (2 : ℝ) ^ (2 * t - 1) := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2_split : (2 : ℝ) ^ (2 * t - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ t * (2 : ℝ) ^ t := by
      have h2t : 2 * t = (2 * t - 1) + 1 := by omega
      have hpow2 : (2 : ℝ) ^ (2 * t) = (2 : ℝ) ^ (2 * t - 1) * 2 := by
        conv_lhs => rw [h2t, pow_succ]
      have hpowt : (2 : ℝ) ^ (2 * t) = (2 : ℝ) ^ t * (2 : ℝ) ^ t := by rw [two_mul, pow_add]
      linarith
    have hnk_lower : (t : ℝ) / 2 * (2 : ℝ) ^ t ≤ (n : ℝ) - k := by
      have hn_real : (t : ℝ) * (2 : ℝ) ^ t ≤ n := by exact_mod_cast htn
      have h2t_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
      have hk_le_t : (k : ℝ) ≤ t := by linarith
      nlinarith
    calc ((k : ℝ) + 1) * (2 : ℝ) ^ (2 * k + 1)
        ≤ (t : ℝ) * (2 : ℝ) ^ (2 * t - 1) := mul_le_mul hk_le h2_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ t * ((t : ℝ) / 2 * (2 : ℝ) ^ t) := by rw [h2_split]; ring
      _ ≤ (2 : ℝ) ^ t * ((n : ℝ) - k) := mul_le_mul_of_nonneg_left hnk_lower (by positivity)
  have hmul_comb : ((n : ℝ) - k) * term n k ≤
      ((n : ℝ) - k) * ((2 : ℝ) ^ t * (Real.exp 1 * (Real.exp 1)⁻¹ ^ t) * term n (k + 1)) := by
    have h_pos_rest : 0 ≤ (Real.exp 1 * (Real.exp 1)⁻¹ ^ t) * term n (k + 1) := by
      have := term_nonneg n (k + 1)
      positivity
    calc ((n : ℝ) - k) * term n k
        ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (2 * k + 1) * ((Real.exp 1 * (Real.exp 1)⁻¹ ^ t) * term n (k + 1)) := by
            linarith [hcomb]
      _ ≤ ((2 : ℝ) ^ t * ((n : ℝ) - k)) * ((Real.exp 1 * (Real.exp 1)⁻¹ ^ t) * term n (k + 1)) :=
            mul_le_mul_of_nonneg_right hpre h_pos_rest
      _ = ((n : ℝ) - k) * ((2 : ℝ) ^ t * (Real.exp 1 * (Real.exp 1)⁻¹ ^ t) * term n (k + 1)) := by ring
  have hle1 : term n k ≤ (2 : ℝ) ^ t * (Real.exp 1 * (Real.exp 1)⁻¹ ^ t) * term n (k + 1) :=
    le_of_mul_le_mul_left hmul_comb hnk_pos
  have he_lt3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have h2e_le : 2 * (Real.exp 1)⁻¹ ≤ 4 / 5 := by
    have he_gt : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith
  have hconst : (2 : ℝ) ^ t * (Real.exp 1 * (Real.exp 1)⁻¹ ^ t) ≤ 3 * (4 / 5 : ℝ) ^ t := by
    calc (2 : ℝ) ^ t * (Real.exp 1 * (Real.exp 1)⁻¹ ^ t)
        = Real.exp 1 * (2 * (Real.exp 1)⁻¹) ^ t := by rw [mul_pow]; ring
      _ ≤ 3 * (4 / 5 : ℝ) ^ t := mul_le_mul he_lt3 (pow_le_pow_left₀ (by positivity) h2e_le t)
          (by positivity) (by norm_num)
  exact hle1.trans (mul_le_mul_of_nonneg_right hconst (term_nonneg n (k + 1)))

private lemma up_ratio {n k : ℕ} (ht : 5 ≤ cutoff n) (hkt : cutoff n + 1 ≤ k) (hkn : k < n) :
    term n (k + 1) ≤ (2 / 3 * (19 / 20 : ℝ) ^ cutoff n) * term n k := by
  set t := cutoff n
  have hn_lt : n < (t + 1) * 2 ^ (t + 1) := lt_cutoff_succ n
  set m : ℕ := n - (k + 1)
  have hnk : n - k = m + 1 := by omega
  set x : ℝ := (2 : ℝ)⁻¹ ^ k
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 1 / 64 := by
    calc x ≤ (2 : ℝ)⁻¹ ^ 6 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      _ = 1 / 64 := by norm_num
  have h1x_ge : 63 / 64 ≤ 1 - x := by linarith
  have hhalf : (2 : ℝ)⁻¹ ^ (k + 1) = x / 2 := by dsimp [x]; rw [pow_succ']; ring
  have hbase : 1 - x / 2 ≤ (1 - x) * Real.exp (32 / 63 * x) := by
    have heq : 1 - x / 2 = (1 - x) * (1 + x / (2 * (1 - x))) := by
      have hne : 1 - x ≠ 0 := by linarith
      field_simp; ring
    have hexp1 : 1 + x / (2 * (1 - x)) ≤ Real.exp (x / (2 * (1 - x))) := by
      simpa [add_comm] using Real.add_one_le_exp (x / (2 * (1 - x)))
    have harg : x / (2 * (1 - x)) ≤ 32 / 63 * x := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hexp2 : Real.exp (x / (2 * (1 - x))) ≤ Real.exp (32 / 63 * x) :=
      Real.exp_le_exp.mpr harg
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (by linarith)
  have hpow_base : (1 - x / 2) ^ m ≤ (1 - x) ^ m * Real.exp (32 / 63 * ((m : ℝ) * x)) := by
    have hp := pow_le_pow_left₀ (by linarith) hbase m
    rw [mul_pow, ← Real.exp_nat_mul] at hp
    refine hp.trans_eq ?_
    congr 2; ring
  have hmx : (m : ℝ) * x ≤ (t : ℝ) + 1 := by
    have hm_le : (m : ℝ) ≤ ((t : ℝ) + 1) * (2 : ℝ) ^ (t + 1) := by
      have : (m : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (k + 1)
      have hn_r : (n : ℝ) < ((t : ℝ) + 1) * (2 : ℝ) ^ (t + 1) := by exact_mod_cast hn_lt
      linarith
    have hx_le_t : x ≤ (2 : ℝ)⁻¹ ^ (t + 1) := by
      dsimp [x]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hkt
    calc (m : ℝ) * x ≤ (((t : ℝ) + 1) * (2 : ℝ) ^ (t + 1)) * (2 : ℝ)⁻¹ ^ (t + 1) :=
          mul_le_mul hm_le hx_le_t (by positivity) (by positivity)
      _ = (t : ℝ) + 1 := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
  have hexp_bound : Real.exp (32 / 63 * ((m : ℝ) * x)) ≤
      Real.exp (32 / 63) * (Real.exp (32 / 63)) ^ t := by
    have h1 : Real.exp (32 / 63 * ((m : ℝ) * x)) ≤ Real.exp (32 / 63 * ((t : ℝ) + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (32 / 63 * ((t : ℝ) + 1)) =
        Real.exp (32 / 63) * (Real.exp (32 / 63)) ^ t := by
      rw [mul_add, mul_one, Real.exp_add, ← Real.exp_nat_mul]
      ring_nf
    exact h1.trans_eq h2
  have h1x_inv : (1 - x) ^ m ≤ (64 / 63 : ℝ) * (1 - x) ^ (n - k) := by
    rw [hnk, pow_succ']
    have hm_nonneg : 0 ≤ (1 - x) ^ m := pow_nonneg (by linarith) m
    nlinarith
  have hpow_comb : (1 - (2 : ℝ)⁻¹ ^ (k + 1)) ^ (n - (k + 1)) ≤
      (64 / 63 * Real.exp (32 / 63) * (Real.exp (32 / 63)) ^ t) * (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k) := by
    rw [hhalf]
    have h1 : (1 - x / 2) ^ m ≤
        (1 - x) ^ m * (Real.exp (32 / 63) * (Real.exp (32 / 63)) ^ t) :=
      hpow_base.trans (mul_le_mul_of_nonneg_left hexp_bound (pow_nonneg (by linarith) m))
    calc (1 - x / 2) ^ m
        ≤ ((64 / 63 : ℝ) * (1 - x) ^ (n - k)) * (Real.exp (32 / 63) * (Real.exp (32 / 63)) ^ t) :=
          h1.trans (mul_le_mul_of_nonneg_right h1x_inv (by positivity))
      _ = (64 / 63 * Real.exp (32 / 63) * (Real.exp (32 / 63)) ^ t) * (1 - x) ^ (n - k) := by ring
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hrel := term_rel hkn
  have hpre : ((n : ℝ) - k) * ((2 : ℝ)⁻¹ ^ (2 * k + 1)) ≤
      ((k : ℝ) + 1) * ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t) := by
    have hn_le : (n : ℝ) - k ≤ ((t : ℝ) + 1) * (2 : ℝ) ^ (t + 1) := by
      have : (n : ℝ) < ((t : ℝ) + 1) * (2 : ℝ) ^ (t + 1) := by exact_mod_cast hn_lt
      linarith
    have hk_ge : (t : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : (t : ℝ) + 1 ≤ k := by exact_mod_cast hkt
      linarith
    have h2_le : (2 : ℝ)⁻¹ ^ (2 * k + 1) ≤ (2 : ℝ)⁻¹ ^ (2 * t + 3) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have hpow_simp : (2 : ℝ) ^ (t + 1) * (2 : ℝ)⁻¹ ^ (2 * t + 3) = (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t := by
      have hsplit : (2 : ℝ)⁻¹ ^ (2 * t + 3) = (2 : ℝ)⁻¹ ^ (t + 1) * ((2 : ℝ)⁻¹ ^ t * (2 : ℝ)⁻¹ ^ 2) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      rw [hsplit, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
      ring
    calc ((n : ℝ) - k) * ((2 : ℝ)⁻¹ ^ (2 * k + 1))
        ≤ (((t : ℝ) + 1) * (2 : ℝ) ^ (t + 1)) * ((2 : ℝ)⁻¹ ^ (2 * t + 3)) :=
          mul_le_mul hn_le h2_le (by positivity) (by positivity)
      _ = ((t : ℝ) + 1) * ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t) := by rw [mul_assoc, hpow_simp]
      _ ≤ ((k : ℝ) + 1) * ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t) :=
          mul_le_mul_of_nonneg_right hk_ge (by positivity)
  have hcomb : ((k : ℝ) + 1) * term n (k + 1) ≤
      ((k : ℝ) + 1) * (((1 / 4 * (2 : ℝ)⁻¹ ^ t) *
        (64 / 63 * Real.exp (32 / 63) * (Real.exp (32 / 63)) ^ t)) * term n k) := by
    have h_lhs : ((k : ℝ) + 1) * term n (k + 1) =
        (((k : ℝ) + 1) * (n.choose (k + 1) : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ (k + 1)) *
          (1 - (2 : ℝ)⁻¹ ^ (k + 1)) ^ (n - (k + 1)) := by
      unfold term; ring
    rw [h_lhs, hrel]
    have hnk_nonneg : 0 ≤ (n : ℝ) - k := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
      linarith
    have hpre_pos : 0 ≤ ((n : ℝ) - k) * ((2 : ℝ)⁻¹ ^ (2 * k + 1)) *
        (n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k := by positivity
    have hstep1 := mul_le_mul_of_nonneg_left hpow_comb hpre_pos
    have hrest : 0 ≤ (64 / 63 * Real.exp (32 / 63) * (Real.exp (32 / 63)) ^ t) *
        ((n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k * (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k)) := by positivity
    calc ((n : ℝ) - k) * ((2 : ℝ)⁻¹ ^ (2 * k + 1)) * (n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k *
          (1 - (2 : ℝ)⁻¹ ^ (k + 1)) ^ (n - (k + 1))
        ≤ ((n : ℝ) - k) * ((2 : ℝ)⁻¹ ^ (2 * k + 1)) *
            ((64 / 63 * Real.exp (32 / 63) * (Real.exp (32 / 63)) ^ t) *
              ((n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k * (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k))) := by
            linarith [hstep1]
      _ ≤ (((k : ℝ) + 1) * ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t)) *
            ((64 / 63 * Real.exp (32 / 63) * (Real.exp (32 / 63)) ^ t) *
              ((n.choose k : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ k * (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - k))) :=
            mul_le_mul_of_nonneg_right hpre hrest
      _ = ((k : ℝ) + 1) * (((1 / 4 * (2 : ℝ)⁻¹ ^ t) *
            (64 / 63 * Real.exp (32 / 63) * (Real.exp (32 / 63)) ^ t)) * term n k) := by
          unfold term; ring
  have hle1 : term n (k + 1) ≤ ((1 / 4 * (2 : ℝ)⁻¹ ^ t) *
      (64 / 63 * Real.exp (32 / 63) * (Real.exp (32 / 63)) ^ t)) * term n k :=
    le_of_mul_le_mul_left hcomb hk1_pos
  have hexp_lt : Real.exp (32 / 63 : ℝ) < 19 / 10 := by
    have hp63 : (Real.exp (32 / 63 : ℝ)) ^ 63 < (19 / 10 : ℝ) ^ 63 := by
      have he32 : (Real.exp (32 / 63 : ℝ)) ^ 63 = (Real.exp 1) ^ 32 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; norm_num
      rw [he32]
      have h3 : (Real.exp 1) ^ 32 < (3 : ℝ) ^ 32 :=
        pow_lt_pow_left₀ Real.exp_one_lt_three (by positivity) (by decide)
      exact lt_trans h3 (by norm_num)
    exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 63 ≠ 0)).mp hp63
  have hbase_le : Real.exp (32 / 63 : ℝ) * (2 : ℝ)⁻¹ ≤ 19 / 20 := by linarith
  have hpref_le : 16 / 63 * Real.exp (32 / 63 : ℝ) ≤ 2 / 3 := by linarith
  have hconst : (1 / 4 * (2 : ℝ)⁻¹ ^ t) * (64 / 63 * Real.exp (32 / 63) * (Real.exp (32 / 63)) ^ t) ≤
      2 / 3 * (19 / 20 : ℝ) ^ t := by
    calc (1 / 4 * (2 : ℝ)⁻¹ ^ t) * (64 / 63 * Real.exp (32 / 63) * (Real.exp (32 / 63)) ^ t)
        = (16 / 63 * Real.exp (32 / 63)) * (Real.exp (32 / 63) * (2 : ℝ)⁻¹) ^ t := by
          rw [mul_pow]; ring
      _ ≤ 2 / 3 * (19 / 20 : ℝ) ^ t :=
          mul_le_mul hpref_le (pow_le_pow_left₀ (by positivity) hbase_le t) (by positivity) (by norm_num)
  exact hle1.trans (mul_le_mul_of_nonneg_right hconst (term_nonneg n k))

private lemma geom_tail_bound (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) (M : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (hstep : ∀ j < M, g (j + 1) ≤ r * g j) :
    ∑ j ∈ Ico 1 (M + 1), g j ≤ 2 * r * g 0 := by
  have hpow : ∀ j ≤ M, g j ≤ r ^ j * g 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hstep j (by omega)
      have h2 := ih (by omega)
      calc g (j + 1) ≤ r * g j := h1
        _ ≤ r * (r ^ j * g 0) := mul_le_mul_of_nonneg_left h2 hr0
        _ = r ^ (j + 1) * g 0 := by rw [pow_succ']; ring
  have hsum : ∑ j ∈ Ico 1 (M + 1), g j ≤ ∑ j ∈ Ico 1 (M + 1), r ^ j * g 0 :=
    sum_le_sum fun j hj => hpow j (by rw [mem_Ico] at hj; omega)
  have hshift : ∑ j ∈ Ico 1 (M + 1), r ^ j * g 0 = (r * ∑ j ∈ range M, r ^ j) * g 0 := by
    rw [← sum_mul, sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_right]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_one]
  have hgeom : ∑ j ∈ range M, r ^ j ≤ 2 := by
    have hmul : (1 - r) * ∑ j ∈ range M, r ^ j = 1 - r ^ M := by
      rw [mul_sum]
      calc ∑ x ∈ range M, (1 - r) * r ^ x
          = ∑ x ∈ range M, (r ^ x - r ^ (x + 1)) := by
            refine sum_congr rfl fun x _ => ?_; rw [pow_succ]; ring
        _ = r ^ 0 - r ^ M := sum_range_sub' (fun x => r ^ x) M
        _ = 1 - r ^ M := by rw [pow_zero]
    have hrn : 0 ≤ r ^ M := pow_nonneg hr0 M
    nlinarith
  calc ∑ j ∈ Ico 1 (M + 1), g j
      ≤ (r * ∑ j ∈ range M, r ^ j) * g 0 := hsum.trans_eq hshift
    _ ≤ (r * 2) * g 0 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom hr0) (hg 0)
    _ = 2 * r * g 0 := by ring

end OMA.P_mo_415141

/-- Proof of `OMA.S_mo_415141.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_415141.main := by
  have hT0 : ∀ᶠ n in atTop, 40 ≤ cutoff n :=
    OMA.P_mo_415141.tendsto_cutoff.eventually (eventually_ge_atTop 40)
  have hbound : ∀ᶠ n in atTop,
      1 ≤ coefficient n / (term n (cutoff n) + term n (cutoff n + 1)) ∧
      coefficient n / (term n (cutoff n) + term n (cutoff n + 1)) ≤
        1 + 6 * (19 / 20 : ℝ) ^ cutoff n := by
    filter_upwards [hT0] with n ht
    set t := cutoff n
    have htn : t * 2 ^ t ≤ n := OMA.P_mo_415141.cutoff_spec n
    have ht1_le_n : t + 1 ≤ n := by
      have h2t : 2 ≤ 2 ^ t := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    have hdenom_pos : 0 < term n t + term n (t + 1) := by
      have ht_pos := OMA.P_mo_415141.term_pos (by omega : 1 ≤ t) (by omega : t ≤ n)
      have ht1_pos := OMA.P_mo_415141.term_pos (by omega : 1 ≤ t + 1) ht1_le_n
      linarith
    have hcoeff : coefficient n = (∑ k ∈ Ico 1 t, term n k) +
        (term n t + term n (t + 1)) + ∑ k ∈ Icc (t + 2) n, term n k := by
      rw [OMA.P_mo_415141.coefficient_eq_sum_term]
      have hsplit1 : Icc 1 n = Icc 1 (t + 1) ∪ Icc (t + 2) n := by
        ext k; simp only [mem_union, mem_Icc]; omega
      have hdisj1 : Disjoint (Icc 1 (t + 1)) (Icc (t + 2) n) := by
        rw [disjoint_left]; intro k hk1 hk2; simp only [mem_Icc] at hk1 hk2; omega
      have hsplit2 : Icc 1 (t + 1) = Ico 1 t ∪ {t, t + 1} := by
        ext k; simp only [mem_union, mem_Icc, mem_Ico, mem_insert, mem_singleton]; omega
      have hdisj2 : Disjoint (Ico 1 t) ({t, t + 1} : Finset ℕ) := by
        rw [disjoint_left]; intro k hk1 hk2; simp only [mem_Ico, mem_insert, mem_singleton] at hk1 hk2; omega
      rw [hsplit1, sum_union hdisj1, hsplit2, sum_union hdisj2]
      have hpair : ∑ k ∈ ({t, t + 1} : Finset ℕ), term n k = term n t + term n (t + 1) :=
        sum_pair (by omega)
      rw [hpair]
    have h_down_sum : ∑ k ∈ Ico 1 t, term n k ≤ 6 * (4 / 5 : ℝ) ^ t * term n t := by
      let g : ℕ → ℝ := fun j => term n (t - j)
      have hg : ∀ j, 0 ≤ g j := fun j => OMA.P_mo_415141.term_nonneg n (t - j)
      have hr : 3 * (4 / 5 : ℝ) ^ t ≤ 1 / 2 := by
        have hp : (4 / 5 : ℝ) ^ t ≤ (4 / 5 : ℝ) ^ 40 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) ht
        have h40 : (4 / 5 : ℝ) ^ 40 ≤ 1 / 6 := by norm_num
        linarith
      have hstep : ∀ j < t - 1, g (j + 1) ≤ (3 * (4 / 5 : ℝ) ^ t) * g j := by
        intro j hj
        dsimp [g]
        have heq : t - j = (t - (j + 1)) + 1 := by omega
        rw [heq]
        exact OMA.P_mo_415141.down_ratio (by omega) (by omega) (by omega)
      have hgb := OMA.P_mo_415141.geom_tail_bound g hg (t - 1) (by positivity) hr hstep
      have hsum_eq : ∑ k ∈ Ico 1 t, term n k = ∑ j ∈ Ico 1 ((t - 1) + 1), g j := by
        refine sum_bij (fun k _ => t - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_Ico] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; simp only [mem_Ico] at hk₁ hk₂; omega
        · intro j hj
          refine ⟨t - j, ?_, ?_⟩
          · simp only [mem_Ico] at hj ⊢; omega
          · simp only [mem_Ico] at hj; omega
        · intro k hk; simp only [mem_Ico] at hk; dsimp [g]; congr 1; omega
      rw [hsum_eq]
      have hgb' : ∑ j ∈ Ico 1 ((t - 1) + 1), g j ≤ 2 * (3 * (4 / 5 : ℝ) ^ t) * g 0 := hgb
      dsimp [g] at hgb'
      simpa [Nat.sub_zero] using by linarith [hgb']
    have h_up_sum : ∑ k ∈ Icc (t + 2) n, term n k ≤ 4 / 3 * (19 / 20 : ℝ) ^ t * term n (t + 1) := by
      let g : ℕ → ℝ := fun j => term n (t + 1 + j)
      have hg : ∀ j, 0 ≤ g j := fun j => OMA.P_mo_415141.term_nonneg n (t + 1 + j)
      have hr : 2 / 3 * (19 / 20 : ℝ) ^ t ≤ 1 / 2 := by
        have hp : (19 / 20 : ℝ) ^ t ≤ (19 / 20 : ℝ) ^ 40 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) ht
        have h40 : (19 / 20 : ℝ) ^ 40 ≤ 1 / 2 := by norm_num
        linarith
      have hstep : ∀ j < n - (t + 1), g (j + 1) ≤ (2 / 3 * (19 / 20 : ℝ) ^ t) * g j := by
        intro j hj
        dsimp [g]
        have heq : t + 1 + (j + 1) = (t + 1 + j) + 1 := by omega
        rw [heq]
        exact OMA.P_mo_415141.up_ratio (by omega) (by omega) (by omega)
      have hgb := OMA.P_mo_415141.geom_tail_bound g hg (n - (t + 1)) (by positivity) hr hstep
      have hsum_eq : ∑ k ∈ Icc (t + 2) n, term n k = ∑ j ∈ Ico 1 (n - (t + 1) + 1), g j := by
        refine sum_bij (fun k _ => k - (t + 1)) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_Icc, mem_Ico] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; simp only [mem_Icc] at hk₁ hk₂; omega
        · intro j hj
          refine ⟨t + 1 + j, ?_, ?_⟩
          · simp only [mem_Ico, mem_Icc] at hj ⊢; omega
          · omega
        · intro k hk; simp only [mem_Icc] at hk; dsimp [g]; congr 1; omega
      rw [hsum_eq]
      dsimp [g] at hgb
      simpa using by linarith [hgb]
    have h45_le : (4 / 5 : ℝ) ^ t ≤ (19 / 20 : ℝ) ^ t :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) t
    have h_down_nonneg : 0 ≤ ∑ k ∈ Ico 1 t, term n k :=
      sum_nonneg fun k _ => OMA.P_mo_415141.term_nonneg n k
    have h_up_nonneg : 0 ≤ ∑ k ∈ Icc (t + 2) n, term n k :=
      sum_nonneg fun k _ => OMA.P_mo_415141.term_nonneg n k
    have ht_nonneg : 0 ≤ term n t := OMA.P_mo_415141.term_nonneg n t
    have ht1_nonneg : 0 ≤ term n (t + 1) := OMA.P_mo_415141.term_nonneg n (t + 1)
    have hlower_num : term n t + term n (t + 1) ≤ coefficient n := by linarith [hcoeff]
    have h_down_le : ∑ k ∈ Ico 1 t, term n k ≤ 6 * (19 / 20 : ℝ) ^ t * term n t := by
      calc ∑ k ∈ Ico 1 t, term n k ≤ 6 * (4 / 5 : ℝ) ^ t * term n t := h_down_sum
        _ ≤ 6 * (19 / 20 : ℝ) ^ t * term n t := by
          exact mul_le_mul_of_nonneg_right (by linarith) ht_nonneg
    have h_up_le : ∑ k ∈ Icc (t + 2) n, term n k ≤ 6 * (19 / 20 : ℝ) ^ t * term n (t + 1) := by
      have hp : 4 / 3 * (19 / 20 : ℝ) ^ t ≤ 6 * (19 / 20 : ℝ) ^ t := by
        have : 0 ≤ (19 / 20 : ℝ) ^ t := by positivity
        linarith
      exact h_up_sum.trans (mul_le_mul_of_nonneg_right hp ht1_nonneg)
    have hupper_num : coefficient n ≤ (1 + 6 * (19 / 20 : ℝ) ^ t) * (term n t + term n (t + 1)) := by
      linarith [hcoeff, h_down_le, h_up_le]
    constructor
    · rw [le_div_iff₀ hdenom_pos, one_mul]
      exact hlower_num
    · rw [div_le_iff₀ hdenom_pos]
      exact hupper_num
  have h_upper_tendsto : Tendsto (fun n => 1 + 6 * (19 / 20 : ℝ) ^ cutoff n) atTop (nhds 1) := by
    have hpow : Tendsto (fun k : ℕ => (19 / 20 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hcomp := hpow.comp OMA.P_mo_415141.tendsto_cutoff
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hcomp) :
      Tendsto (fun n => (1 : ℝ) + 6 * (19 / 20 : ℝ) ^ cutoff n) atTop (nhds (1 + 6 * 0)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_tendsto
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
