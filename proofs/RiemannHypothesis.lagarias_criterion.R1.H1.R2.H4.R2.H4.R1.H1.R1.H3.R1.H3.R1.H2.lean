import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H3_R1_H3_R1
import Mathlib

namespace AuxY2ElemWin
open Real Finset

noncomputable abbrev y2MajorantLocal (H : ℝ) : ℝ :=
  (2 - 2 * (Real.log H)⁻¹ + 8 * ((Real.log H)⁻¹) ^ 2) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) -
      24 * (∑ j ∈ Finset.range 8, (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ j * H ^ (-(1 / 2 : ℝ)) *
        ((Real.log ((16 / 9 : ℝ) ^ (j + 1) * H)) ^ 4)⁻¹) +
    (3 / 2 - (3 / 4 : ℝ) * (Real.log H)⁻¹ + (9 / 4 : ℝ) * ((Real.log H)⁻¹) ^ 2) * H ^ (-(2 / 3 : ℝ)) * (Real.log H)⁻¹ +
    (5 / 4 - (5 / 16 : ℝ) * (Real.log H)⁻¹ + (25 / 32 : ℝ) * ((Real.log H)⁻¹) ^ 2) * H ^ (-(4 / 5 : ℝ)) * (Real.log H)⁻¹ +
    ((202 / 1815 : ℝ) * H ^ (-(3 / 4 : ℝ)) +
     (504 / 3025 : ℝ) * H ^ (-(5 / 6 : ℝ)) +
     (302 / 1089 : ℝ) * H ^ (-(9 / 10 : ℝ))) * (Real.log H)⁻¹


private lemma YJ_elem {x b : ℝ} {a d : Nat} (hx : 0 < x) (hb : 0 ≤ b) (hd : 0 < d) (h : 1 ≤ b ^ d * x ^ a) :
    x ^ (-((a : ℝ) / (d : ℝ))) ≤ b := by
  have qb : (0 : ℝ) < d := by exact_mod_cast hd
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx.le _) hb qb).mp
  rw [← Real.rpow_mul hx.le]
  have qc : (-((a : ℝ) / (d : ℝ))) * (d : ℝ) = -(a : ℝ) := by field_simp
  rw [qc, Real.rpow_neg hx.le, Real.rpow_natCast, Real.rpow_natCast]
  have qd := pow_pos hx a
  have qa : (x ^ a)⁻¹ * x ^ a = 1 := by field_simp
  nlinarith

private lemma Vz_elem {x r s a b : ℝ} (hx : 1 < x) (ha : 0 ≤ a) (h : x ^ s ≤ b) :
    a * x ^ (r + s) * (Real.log x)⁻¹ ≤ a * b * (x ^ r * (Real.log x)⁻¹) := by
  have qc : 0 < x := lt_trans zero_lt_one hx
  have qa := Real.log_pos hx
  rw [Real.rpow_add qc]
  calc a * (x ^ r * x ^ s) * (Real.log x)⁻¹ = a * x ^ s * (x ^ r * (Real.log x)⁻¹) := by ring
    _ ≤ a * b * (x ^ r * (Real.log x)⁻¹) := by gcongr

private lemma log_ge_rat100 {p x : ℕ} (hx : (0 : ℝ) < x)
    (ht : 27183 ^ p ≤ x ^ 100 * 10000 ^ p) : (p : ℝ) / 100 ≤ Real.log (x : ℝ) := by
  rw [Real.le_log_iff_exp_le hx]
  by_contra! hlt
  have hp := pow_lt_pow_left₀ hlt hx.le (by decide : 100 ≠ 0)
  rw [← Real.exp_nat_mul, show ((100 : ℕ) : ℝ) * ((p : ℝ) / 100) = (p : ℝ) by push_cast; ring,
      show Real.exp (p : ℝ) = (Real.exp 1) ^ p by simp] at hp
  have he : (Real.exp 1) ^ p ≤ (27183 / 10000 : ℝ) ^ p :=
    pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) p
  have htR : (27183 : ℝ) ^ p ≤ (x : ℝ) ^ 100 * (10000 : ℝ) ^ p := by exact_mod_cast ht
  have hdiv : (27183 / 10000 : ℝ) ^ p ≤ (x : ℝ) ^ 100 := by
    rw [div_pow, div_le_iff₀ (by positivity)]; exact htR
  linarith

private lemma log_le_rat100 {p x : ℕ} (hx : (0 : ℝ) < x)
    (ht : x ^ 100 * 100000 ^ p ≤ 271828 ^ p) : Real.log (x : ℝ) ≤ (p : ℝ) / 100 := by
  rw [Real.log_le_iff_le_exp hx]
  by_contra! hlt
  have hp := pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by decide : 100 ≠ 0)
  rw [← Real.exp_nat_mul, show ((100 : ℕ) : ℝ) * ((p : ℝ) / 100) = (p : ℝ) by push_cast; ring,
      show Real.exp (p : ℝ) = (Real.exp 1) ^ p by simp] at hp
  have he : (271828 / 100000 : ℝ) ^ p ≤ (Real.exp 1) ^ p :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) p
  have htR : (x : ℝ) ^ 100 * (100000 : ℝ) ^ p ≤ (271828 : ℝ) ^ p := by exact_mod_cast ht
  have hdiv : (x : ℝ) ^ 100 ≤ (271828 / 100000 : ℝ) ^ p := by
    rw [div_pow, le_div_iff₀ (by positivity)]; exact htR
  linarith

private lemma log16_9_le : Real.log (16 / 9 : ℝ) ≤ 5754 / 10000 := by
  have hl43 := Real.log_div_le_sum_range_add (x := (1 / 7 : ℝ)) (by norm_num) (by norm_num) 3
  have h43_eq : (1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ)) = 4 / 3 := by norm_num
  rw [h43_eq] at hl43
  norm_num [Finset.sum_range_succ] at hl43
  have h169 : Real.log (16 / 9 : ℝ) = 2 * Real.log (4 / 3 : ℝ) := by
    rw [show (16 / 9 : ℝ) = (4 / 3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

private lemma step_log_term {H L : ℝ} (hH : 1 < H) (hL_pos : 0 < L) (hlogH : Real.log H ≤ L) (j : ℕ) :
    (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ j * H ^ (-(1 / 2 : ℝ)) * ((L + ((j : ℝ) + 1) * (5754 / 10000 : ℝ)) ^ 4)⁻¹ ≤
      (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ j * H ^ (-(1 / 2 : ℝ)) * ((Real.log ((16 / 9 : ℝ) ^ (j + 1) * H)) ^ 4)⁻¹ := by
  have hH0 : 0 < H := lt_trans zero_lt_one hH
  have h16_ge1 : (1 : ℝ) ≤ (16 / 9 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
  have hy_gt1 : 1 < (16 / 9 : ℝ) ^ (j + 1) * H := by nlinarith
  have hlogy_pos : 0 < Real.log ((16 / 9 : ℝ) ^ (j + 1) * H) := Real.log_pos hy_gt1
  have hlogy_le : Real.log ((16 / 9 : ℝ) ^ (j + 1) * H) ≤ L + ((j : ℝ) + 1) * (5754 / 10000 : ℝ) := by
    rw [Real.log_mul (by positivity) hH0.ne', Real.log_pow]
    push_cast; nlinarith [log16_9_le, hlogH]
  have hp4 : (Real.log ((16 / 9 : ℝ) ^ (j + 1) * H)) ^ 4 ≤ (L + ((j : ℝ) + 1) * (5754 / 10000 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlogy_pos.le hlogy_le 4
  have hi4 : ((L + ((j : ℝ) + 1) * (5754 / 10000 : ℝ)) ^ 4)⁻¹ ≤ ((Real.log ((16 / 9 : ℝ) ^ (j + 1) * H)) ^ 4)⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le (pow_pos hlogy_pos 4) hp4
  exact mul_le_mul_of_nonneg_left hi4 (by positivity)


private lemma y2_sub_gen {lo hi p_lo p_hi : ℕ} {H l_lo l_hi v_min v_max c_uf4 b16 b310 b14 b13 b25 c3_fac c5_fac : ℝ}
    (hlo : (lo : ℝ) ≤ H) (hhi : H ≤ (hi : ℝ)) (_h74 : 74500 ≤ H)
    (ht_lo : 27183 ^ p_lo ≤ lo ^ 100 * 10000 ^ p_lo)
    (ht_hi : hi ^ 100 * 100000 ^ p_hi ≤ 271828 ^ p_hi)
    (heq_llo : (p_lo : ℝ) / 100 = l_lo) (heq_lhi : (p_hi : ℝ) / 100 = l_hi)
    (hl_pos : 0 < l_lo ∧ 0 < l_hi)
    (hv_eq : l_hi⁻¹ = v_min ∧ l_lo⁻¹ = v_max)
    (hc_uf4 : 0 ≤ c_uf4 ∧ c_uf4 ≤ ∑ j ∈ Finset.range 8, (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ j * ((l_hi + ((j : ℝ) + 1) * (5754 / 10000 : ℝ)) ^ 4)⁻¹)
    (hb16 : 0 ≤ b16 ∧ 1 ≤ b16 ^ 6 * (lo : ℝ) ^ 1)
    (hb310 : 0 ≤ b310 ∧ 1 ≤ b310 ^ 10 * (lo : ℝ) ^ 3)
    (hb14 : 0 ≤ b14 ∧ 1 ≤ b14 ^ 4 * (lo : ℝ) ^ 1)
    (hb13 : 0 ≤ b13 ∧ 1 ≤ b13 ^ 3 * (lo : ℝ) ^ 1)
    (hb25 : 0 ≤ b25 ∧ 1 ≤ b25 ^ 5 * (lo : ℝ) ^ 2)
    (hc3 : 0 ≤ c3_fac ∧ 3 / 2 - (3 / 4 : ℝ) * v_min + (9 / 4 : ℝ) * v_max ^ 2 ≤ c3_fac)
    (hc5 : 0 ≤ c5_fac ∧ 5 / 4 - (5 / 16 : ℝ) * v_min + (25 / 32 : ℝ) * v_max ^ 2 ≤ c5_fac)
    (htot : (2 - 2 * v_min + 8 * v_max ^ 2 - 24 * (c_uf4 * l_lo)) + c3_fac * b16 + c5_fac * b310 +
      ((202 / 1815 : ℝ) * b14 +
       (504 / 3025 : ℝ) * b13 +
       (302 / 1089 : ℝ) * b25) ≤ 43 / 20)
    (hlo_pos : (0 : ℝ) < lo ∧ (0 : ℝ) < hi) :
    (2 - 2 * (Real.log H)⁻¹ + 8 * ((Real.log H)⁻¹) ^ 2) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) -
      24 * (∑ j ∈ Finset.range 8, (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ j * H ^ (-(1 / 2 : ℝ)) *
        ((Real.log ((16 / 9 : ℝ) ^ (j + 1) * H)) ^ 4)⁻¹) +
    (3 / 2 - (3 / 4 : ℝ) * (Real.log H)⁻¹ + (9 / 4 : ℝ) * ((Real.log H)⁻¹) ^ 2) * H ^ (-(2 / 3 : ℝ)) * (Real.log H)⁻¹ +
    (5 / 4 - (5 / 16 : ℝ) * (Real.log H)⁻¹ + (25 / 32 : ℝ) * ((Real.log H)⁻¹) ^ 2) * H ^ (-(4 / 5 : ℝ)) * (Real.log H)⁻¹ +
    ((202 / 1815 : ℝ) * H ^ (-(3 / 4 : ℝ)) +
     (504 / 3025 : ℝ) * H ^ (-(5 / 6 : ℝ)) +
     (302 / 1089 : ℝ) * H ^ (-(9 / 10 : ℝ))) * (Real.log H)⁻¹ ≤
    (43 / 20 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) := by
  have h0 : 0 < H := lt_of_lt_of_le hlo_pos.1 hlo
  have h1 : 1 < H := by linarith [_h74]
  have hlog_pos : 0 < Real.log H := Real.log_pos h1
  set U : ℝ := H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹
  have hU_nn : 0 ≤ U := by positivity
  set v : ℝ := (Real.log H)⁻¹
  have hv_pos : 0 < v := inv_pos.mpr hlog_pos
  have hlog_lo : l_lo ≤ Real.log H := by
    rw [← heq_llo]; exact (log_ge_rat100 hlo_pos.1 ht_lo).trans (Real.log_le_log hlo_pos.1 hlo)
  have hlog_hi : Real.log H ≤ l_hi := by
    rw [← heq_lhi]; exact (Real.log_le_log h0 hhi).trans (log_le_rat100 hlo_pos.2 ht_hi)
  have hv_min : v_min ≤ v := by
    rw [← hv_eq.1]; dsimp [v]; simpa [one_div] using one_div_le_one_div_of_le hlog_pos hlog_hi
  have hv_max : v ≤ v_max := by
    rw [← hv_eq.2]; dsimp [v]; simpa [one_div] using one_div_le_one_div_of_le hl_pos.1 hlog_lo
  have hv_sq : v ^ 2 ≤ v_max ^ 2 := by nlinarith [hv_pos, hv_max]
  rcases hc_uf4 with ⟨hc_nn, hc_sum⟩
  have hsum_ge : c_uf4 * H ^ (-(1 / 2 : ℝ)) ≤
      ∑ j ∈ Finset.range 8, (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ j * H ^ (-(1 / 2 : ℝ)) *
        ((Real.log ((16 / 9 : ℝ) ^ (j + 1) * H)) ^ 4)⁻¹ := by
    have h1' : (∑ j ∈ Finset.range 8, (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ j * ((l_hi + ((j : ℝ) + 1) * (5754 / 10000 : ℝ)) ^ 4)⁻¹) * H ^ (-(1 / 2 : ℝ)) ≤
        ∑ j ∈ Finset.range 8, (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ j * H ^ (-(1 / 2 : ℝ)) *
          ((Real.log ((16 / 9 : ℝ) ^ (j + 1) * H)) ^ 4)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      have hst := step_log_term h1 hl_pos.2 hlog_hi j
      linarith
    exact (mul_le_mul_of_nonneg_right hc_sum (by positivity)).trans h1'
  have huf4_u : (c_uf4 * l_lo) * U ≤
      ∑ j ∈ Finset.range 8, (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ j * H ^ (-(1 / 2 : ℝ)) *
        ((Real.log ((16 / 9 : ℝ) ^ (j + 1) * H)) ^ 4)⁻¹ := by
    have hid : H ^ (-(1 / 2 : ℝ)) = Real.log H * U := by
      dsimp [U]; field_simp [hlog_pos.ne']
    have hm : (c_uf4 * l_lo) * U ≤ c_uf4 * (Real.log H * U) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog_lo hU_nn) hc_nn
    rw [← hid] at hm; exact hm.trans hsum_ge
  have hp16 : H ^ (-(1 / 6 : ℝ)) ≤ b16 := by
    simpa using YJ_elem (a := 1) (d := 6) (b := b16) h0 hb16.1 (by omega)
      (hb16.2.trans (mul_le_mul_of_nonneg_left (by simpa using hlo) (pow_nonneg hb16.1 6)))
  have hp310 : H ^ (-(3 / 10 : ℝ)) ≤ b310 := by
    simpa using YJ_elem (a := 3) (d := 10) (b := b310) h0 hb310.1 (by omega)
      (hb310.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo_pos.1.le hlo 3) (pow_nonneg hb310.1 10)))
  have hp14 : H ^ (-(1 / 4 : ℝ)) ≤ b14 := by
    simpa using YJ_elem (a := 1) (d := 4) (b := b14) h0 hb14.1 (by omega)
      (hb14.2.trans (mul_le_mul_of_nonneg_left (by simpa using hlo) (pow_nonneg hb14.1 4)))
  have hp13 : H ^ (-(1 / 3 : ℝ)) ≤ b13 := by
    simpa using YJ_elem (a := 1) (d := 3) (b := b13) h0 hb13.1 (by omega)
      (hb13.2.trans (mul_le_mul_of_nonneg_left (by simpa using hlo) (pow_nonneg hb13.1 3)))
  have hp25 : H ^ (-(2 / 5 : ℝ)) ≤ b25 := by
    simpa using YJ_elem (a := 2) (d := 5) (b := b25) h0 hb25.1 (by omega)
      (hb25.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo_pos.1.le hlo 2) (pow_nonneg hb25.1 5)))
  have hvz3 := Vz_elem (r := -(1 / 2 : ℝ)) h1 hc3.1 hp16
  have ht3 : (3 / 2 - (3 / 4 : ℝ) * (Real.log H)⁻¹ + (9 / 4 : ℝ) * ((Real.log H)⁻¹) ^ 2) * H ^ (-(2 / 3 : ℝ)) * (Real.log H)⁻¹ ≤
      (c3_fac * b16) * U := by
    have hr : -(1 / 2 : ℝ) + -(1 / 6 : ℝ) = -(2 / 3 : ℝ) := by norm_num
    rw [hr] at hvz3; dsimp [U] at hvz3 ⊢
    have hcf : 3 / 2 - (3 / 4 : ℝ) * (Real.log H)⁻¹ + (9 / 4 : ℝ) * ((Real.log H)⁻¹) ^ 2 ≤ c3_fac := by
      change 3 / 2 - (3 / 4 : ℝ) * v + (9 / 4 : ℝ) * v ^ 2 ≤ _; linarith [hv_min, hv_sq, hc3.2]
    have hm := mul_le_mul_of_nonneg_right hcf (by positivity : 0 ≤ H ^ (-(2 / 3 : ℝ)) * (Real.log H)⁻¹)
    linarith [hm, hvz3]
  have hvz5 := Vz_elem (r := -(1 / 2 : ℝ)) h1 hc5.1 hp310
  have ht5 : (5 / 4 - (5 / 16 : ℝ) * (Real.log H)⁻¹ + (25 / 32 : ℝ) * ((Real.log H)⁻¹) ^ 2) * H ^ (-(4 / 5 : ℝ)) * (Real.log H)⁻¹ ≤
      (c5_fac * b310) * U := by
    have hr : -(1 / 2 : ℝ) + -(3 / 10 : ℝ) = -(4 / 5 : ℝ) := by norm_num
    rw [hr] at hvz5; dsimp [U] at hvz5 ⊢
    have hcf : 5 / 4 - (5 / 16 : ℝ) * (Real.log H)⁻¹ + (25 / 32 : ℝ) * ((Real.log H)⁻¹) ^ 2 ≤ c5_fac := by
      change 5 / 4 - (5 / 16 : ℝ) * v + (25 / 32 : ℝ) * v ^ 2 ≤ _; linarith [hv_min, hv_sq, hc5.2]
    have hm := mul_le_mul_of_nonneg_right hcf (by positivity : 0 ≤ H ^ (-(4 / 5 : ℝ)) * (Real.log H)⁻¹)
    linarith [hm, hvz5]
  have ve2 := Vz_elem (r := -(1 / 2 : ℝ)) h1 (by norm_num : (0 : ℝ) ≤ 202 / 1815) hp14
  have ve3 := Vz_elem (r := -(1 / 2 : ℝ)) h1 (by norm_num : (0 : ℝ) ≤ 504 / 3025) hp13
  have ve5 := Vz_elem (r := -(1 / 2 : ℝ)) h1 (by norm_num : (0 : ℝ) ≤ 302 / 1089) hp25
  norm_num at ve2 ve3 ve5
  have ht2 : (2 - 2 * (Real.log H)⁻¹ + 8 * ((Real.log H)⁻¹) ^ 2) * U ≤ (2 - 2 * v_min + 8 * v_max ^ 2) * U :=
    mul_le_mul_of_nonneg_right (by change 2 - 2 * v + 8 * v ^ 2 ≤ _; linarith [hv_min, hv_sq]) hU_nn
  have htot_u := mul_le_mul_of_nonneg_right htot hU_nn
  dsimp [U] at ht2 huf4_u ht3 ht5 ve2 ve3 ve5 htot_u ⊢
  linarith [ht2, huf4_u, ht3, ht5, ve2, ve3, ve5, htot_u]


private lemma y2_sub_0 {H : ℝ} (hlo : 74500 ≤ H) (hhi : H ≤ 78500) :
    y2MajorantLocal H ≤ (43 / 20 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) :=
  y2_sub_gen (lo := 74500) (hi := 78500) (by norm_num; linarith) (by norm_num; linarith) (by linarith)
    (p_lo := 1121) (p_hi := 1128)
    (l_lo := 1121 / 100) (l_hi := 282 / 25)
    (v_min := 25 / 282) (v_max := 100 / 1121)
    (c_uf4 := 661 / 10000000)
    (b16 := 771 / 5000) (b310 := 173 / 5000)
    (b14 := 61 / 1000) (b13 := 3 / 125) (b25 := 23 / 2000)
    (c3_fac := 685789499 / 472497016) (c5_fac := 6965625115 / 5669964192)
    (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma y2_sub_1 {H : ℝ} (hlo : 78500 ≤ H) (hhi : H ≤ 85000) :
    y2MajorantLocal H ≤ (43 / 20 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) :=
  y2_sub_gen (lo := 78500) (hi := 85000) (by norm_num; linarith) (by norm_num; linarith) (by linarith)
    (p_lo := 1127) (p_hi := 1136)
    (l_lo := 1127 / 100) (l_hi := 284 / 25)
    (v_min := 25 / 284) (v_max := 100 / 1127)
    (c_uf4 := 129 / 2000000)
    (b16 := 153 / 1000) (b310 := 171 / 5000)
    (b14 := 3 / 50) (b13 := 47 / 2000) (b25 := 23 / 2000)
    (c3_fac := 2094600141 / 1442866544) (c5_fac := 7091066595 / 5771466176)
    (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma y2_sub_2 {H : ℝ} (hlo : 85000 ≤ H) (hhi : H ≤ 96000) :
    y2MajorantLocal H ≤ (43 / 20 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) :=
  y2_sub_gen (lo := 85000) (hi := 96000) (by norm_num; linarith) (by norm_num; linarith) (by linarith)
    (p_lo := 1135) (p_hi := 1148)
    (l_lo := 227 / 20) (l_hi := 287 / 25)
    (v_min := 25 / 287) (v_max := 20 / 227)
    (c_uf4 := 621 / 10000000)
    (b16 := 151 / 1000) (b310 := 167 / 5000)
    (b14 := 59 / 1000) (b13 := 23 / 1000) (b25 := 11 / 1000)
    (c3_fac := 85901463 / 59155292) (c5_fac := 290770335 / 236621168)
    (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma y2_sub_3 {H : ℝ} (hlo : 96000 ≤ H) (hhi : H ≤ 118000) :
    y2MajorantLocal H ≤ (43 / 20 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) :=
  y2_sub_gen (lo := 96000) (hi := 118000) (by norm_num; linarith) (by norm_num; linarith) (by linarith)
    (p_lo := 1147) (p_hi := 1168)
    (l_lo := 1147 / 100) (l_hi := 292 / 25)
    (v_min := 25 / 292) (v_max := 100 / 1147)
    (c_uf4 := 73 / 1250000)
    (b16 := 739 / 5000) (b310 := 161 / 5000)
    (b14 := 57 / 1000) (b13 := 11 / 500) (b25 := 21 / 2000)
    (c3_fac := 2232556293 / 1536631312) (c5_fac := 7555205435 / 6146525248)
    (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma y2_sub_4 {H : ℝ} (hlo : 118000 ≤ H) (hhi : H ≤ 158000) :
    y2MajorantLocal H ≤ (43 / 20 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) :=
  y2_sub_gen (lo := 118000) (hi := 158000) (by norm_num; linarith) (by norm_num; linarith) (by linarith)
    (p_lo := 1167) (p_hi := 1198)
    (l_lo := 1167 / 100) (l_hi := 599 / 50)
    (v_min := 50 / 599) (v_max := 100 / 1167)
    (c_uf4 := 533 / 10000000)
    (b16 := 357 / 2500) (b310 := 151 / 5000)
    (b14 := 27 / 500) (b13 := 41 / 2000) (b25 := 19 / 2000)
    (c3_fac := 131784881 / 90641279) (c5_fac := 8024916485 / 6526172088)
    (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma y2_sub_5 {H : ℝ} (hlo : 158000 ≤ H) (hhi : H ≤ 218000) :
    y2MajorantLocal H ≤ (43 / 20 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) :=
  y2_sub_gen (lo := 158000) (hi := 218000) (by norm_num; linarith) (by norm_num; linarith) (by linarith)
    (p_lo := 1197) (p_hi := 1230)
    (l_lo := 1197 / 100) (l_hi := 123 / 10)
    (v_min := 10 / 123) (v_max := 100 / 1197)
    (c_uf4 := 97 / 2000000)
    (b16 := 681 / 5000) (b310 := 69 / 2500)
    (b14 := 101 / 2000) (b13 := 37 / 2000) (b25 := 17 / 2000)
    (c3_fac := 9495359 / 6527241) (c5_fac := 578074115 / 469961352)
    (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma y2_sub_6 {H : ℝ} (hlo : 218000 ≤ H) (hhi : H ≤ 300000) :
    y2MajorantLocal H ≤ (43 / 20 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) :=
  y2_sub_gen (lo := 218000) (hi := 300000) (by norm_num; linarith) (by norm_num; linarith) (by linarith)
    (p_lo := 1229) (p_hi := 1262)
    (l_lo := 1229 / 100) (l_hi := 631 / 50)
    (v_min := 50 / 631) (v_max := 100 / 1229)
    (c_uf4 := 221 / 5000000)
    (b16 := 129 / 1000) (b310 := 63 / 2500)
    (b14 := 93 / 2000) (b13 := 17 / 1000) (b25 := 3 / 400)
    (c3_fac := 1387188369 / 953088271) (c5_fac := 9381515085 / 7624706168)
    (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end AuxY2ElemWin

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro H hlo hhi
  open AuxY2ElemWin in
  by_cases c0 : H ≤ 78500
  · exact y2_sub_0 hlo c0
  · by_cases c1 : H ≤ 85000
    · exact y2_sub_1 (by linarith) c1
    · by_cases c2 : H ≤ 96000
      · exact y2_sub_2 (by linarith) c2
      · by_cases c3 : H ≤ 118000
        · exact y2_sub_3 (by linarith) c3
        · by_cases c4 : H ≤ 158000
          · exact y2_sub_4 (by linarith) c4
          · by_cases c5 : H ≤ 218000
            · exact y2_sub_5 (by linarith) c5
            · exact y2_sub_6 (by linarith) hhi.le
