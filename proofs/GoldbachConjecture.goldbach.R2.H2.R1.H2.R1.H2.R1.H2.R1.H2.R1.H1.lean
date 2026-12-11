import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`)

Proves the calculus-free telescoping majorant using `G(u) := (log u)^2 - 2 / u` and
`Real.log_le_sub_one_of_pos`.
-/

namespace AuxTotientInnerTelescoping

open Finset
open scoped BigOperators

noncomputable def G (u : ℝ) : ℝ := (Real.log u) ^ 2 - 2 / u

lemma log_three_le : Real.log (3 : ℝ) ≤ 221 / 200 := by
  have hpow : (3 : ℝ) ≤ (201 / 200 : ℝ) ^ (221 : ℕ) := by norm_num
  have h1 : Real.log (3 : ℝ) ≤ Real.log ((201 / 200 : ℝ) ^ (221 : ℕ)) :=
    Real.log_le_log (by norm_num) hpow
  rw [Real.log_pow] at h1
  have hstep : Real.log (201 / 200 : ℝ) ≤ 1 / 200 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 201 / 200)
    linarith
  linarith

lemma log_five_ge : (8 / 5 : ℝ) ≤ Real.log (5 : ℝ) := by
  have hpow : (100 / 99 : ℝ) ^ (160 : ℕ) ≤ (5 : ℝ) := by norm_num
  have h1 : Real.log ((100 / 99 : ℝ) ^ (160 : ℕ)) ≤ Real.log (5 : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h1
  have hstep : (1 / 100 : ℝ) ≤ Real.log (100 / 99 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 99 / 100)
    have hinv : Real.log (99 / 100 : ℝ) = - Real.log (100 / 99 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  linarith

lemma odd_filter_eq_image {M : ℕ} (hM : 1 ≤ M) :
    (Finset.Icc 1 M).filter Odd = (Finset.range ((M - 1) / 2 + 1)).image (fun j => 2 * j + 1) := by
  ext f
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hf1, hfM⟩, ⟨j, rfl⟩⟩
    exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩

lemma inv_odd_step {j : ℕ} (hj : 1 ≤ j) :
    (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (Real.log ((2 * j + 1 : ℕ) : ℝ) - Real.log ((2 * j - 1 : ℕ) : ℝ)) := by
  set a : ℝ := ((2 * j - 1 : ℕ) : ℝ)
  set b : ℝ := ((2 * j + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := by
    dsimp [a]
    have : 0 < 2 * j - 1 := by omega
    exact_mod_cast this
  have hb_pos : 0 < b := by
    dsimp [b]
    have : 0 < 2 * j + 1 := by omega
    exact_mod_cast this
  have hba : b - a = 2 := by
    dsimp [a, b]
    have hsub : (2 * j - 1 : ℕ) + 2 = 2 * j + 1 := by omega
    have hcast : ((2 * j - 1 : ℕ) : ℝ) + 2 = ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast hsub
    linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
  rw [Real.log_div ha_pos.ne' hb_pos.ne'] at hlog
  have hdiff : a / b - 1 = - (2 / b) := by
    field_simp [hb_pos.ne']
    linarith
  rw [hdiff] at hlog
  have h1 : (1 : ℝ) / b = (1 / 2 : ℝ) * (2 / b) := by ring
  linarith

lemma sum_inv_odd_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ f ∈ (Finset.Icc 1 M).filter Odd, (1 : ℝ) / (f : ℝ)) ≤
      (1 / 2 : ℝ) * Real.log (M : ℝ) + 1 := by
  set K := (M - 1) / 2
  have hinj : ∀ j1 ∈ Finset.range (K + 1), ∀ j2 ∈ Finset.range (K + 1),
      2 * j1 + 1 = 2 * j2 + 1 → j1 = j2 := by
    intro j1 _ j2 _ h; omega
  rw [odd_filter_eq_image hM, Finset.sum_image hinj, Finset.sum_range_succ']
  simp only [Nat.mul_zero, zero_add, Nat.cast_one, div_self one_ne_zero]
  have htel :
      (∑ i ∈ Finset.range K, (1 : ℝ) / ((2 * (i + 1) + 1 : ℕ) : ℝ)) ≤
      ∑ i ∈ Finset.range K,
        (1 / 2 : ℝ) * (Real.log ((2 * (i + 1) + 1 : ℕ) : ℝ) - Real.log ((2 * i + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hstep := inv_odd_step (j := i + 1) (by omega)
    have hsub : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
    rw [hsub] at hstep
    exact hstep
  have hsum_eq :
      (∑ i ∈ Finset.range K,
        (1 / 2 : ℝ) * (Real.log ((2 * (i + 1) + 1 : ℕ) : ℝ) - Real.log ((2 * i + 1 : ℕ) : ℝ))) =
      (1 / 2 : ℝ) * Real.log ((2 * K + 1 : ℕ) : ℝ) := by
    rw [← Finset.mul_sum]
    have hs := Finset.sum_range_sub (fun i => Real.log ((2 * i + 1 : ℕ) : ℝ)) K
    rw [hs]
    simp [Real.log_one]
  have hK_le : ((2 * K + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
    have : 2 * K + 1 ≤ M := by omega
    exact_mod_cast this
  have hlog_le : Real.log ((2 * K + 1 : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by positivity) hK_le
  linarith

lemma log_div_odd_step {j : ℕ} (hj : 2 ≤ j) :
    Real.log ((2 * j + 1 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ≤
      (1 / 4 : ℝ) * (G ((2 * j + 1 : ℕ) : ℝ) - G ((2 * j - 1 : ℕ) : ℝ)) := by
  set a : ℝ := ((2 * j - 1 : ℕ) : ℝ)
  set b : ℝ := ((2 * j + 1 : ℕ) : ℝ)
  have ha3 : (3 : ℝ) ≤ a := by
    dsimp [a]
    have : 3 ≤ 2 * j - 1 := by omega
    exact_mod_cast this
  have hb5 : (5 : ℝ) ≤ b := by
    dsimp [b]
    have : 5 ≤ 2 * j + 1 := by omega
    exact_mod_cast this
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hba : b - a = 2 := by
    dsimp [a, b]
    have hsub : (2 * j - 1 : ℕ) + 2 = 2 * j + 1 := by omega
    have hcast : ((2 * j - 1 : ℕ) : ℝ) + 2 = ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast hsub
    linarith
  have h_lo : 2 / b ≤ Real.log b - Real.log a := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    rw [Real.log_div ha_pos.ne' hb_pos.ne'] at h
    have hd : a / b - 1 = - (2 / b) := by field_simp [hb_pos.ne']; linarith
    linarith
  have h_hi : Real.log b - Real.log a ≤ 2 / a := by
    have h := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    rw [Real.log_div hb_pos.ne' ha_pos.ne'] at h
    have hd : b / a - 1 = 2 / a := by field_simp [ha_pos.ne']; linarith
    linarith
  have hlogb_ge : (8 / 5 : ℝ) ≤ Real.log b :=
    log_five_ge.trans (Real.log_le_log (by norm_num) hb5)
  have h2a_le : 2 / a ≤ 2 / 3 := by
    rw [div_le_div_iff₀ ha_pos (by norm_num)]
    linarith
  have hpos_factor : 0 ≤ 2 * Real.log b - 2 / a := by linarith
  have hsum_lo : 2 * Real.log b - 2 / a ≤ Real.log b + Real.log a := by linarith
  have hprod :
      (2 / b) * (2 * Real.log b - 2 / a) ≤ (Real.log b - Real.log a) * (Real.log b + Real.log a) :=
    mul_le_mul h_lo hsum_lo hpos_factor (le_trans (by positivity) h_lo)
  have halg :
      (2 / b) * (2 * Real.log b - 2 / a) =
        4 * (Real.log b / b) - (2 / a - 2 / b) := by
    field_simp [ha_pos.ne', hb_pos.ne']
    nlinarith [hba]
  have hsq : (Real.log b - Real.log a) * (Real.log b + Real.log a) = (Real.log b) ^ 2 - (Real.log a) ^ 2 := by
    ring
  dsimp [G]
  linarith

lemma sum_log_div_odd_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ f ∈ (Finset.Icc 1 M).filter Odd, Real.log (f : ℝ) / (f : ℝ)) ≤
      (1 / 4 : ℝ) * (Real.log (M : ℝ)) ^ 2 + (3 / 20 : ℝ) := by
  set K := (M - 1) / 2
  have hinj : ∀ j1 ∈ Finset.range (K + 1), ∀ j2 ∈ Finset.range (K + 1),
      2 * j1 + 1 = 2 * j2 + 1 → j1 = j2 := by
    intro j1 _ j2 _ h; omega
  rw [odd_filter_eq_image hM, Finset.sum_image hinj]
  by_cases hK0 : K = 0
  · rw [hK0]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.mul_zero, Nat.cast_one,
      Real.log_one, zero_div]
    positivity
  · by_cases hK1 : K = 1
    · rw [hK1]
      have hM3 : (3 : ℝ) ≤ (M : ℝ) := by
        have : 3 ≤ M := by omega
        exact_mod_cast this
      have hlog3_le_M : Real.log (3 : ℝ) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by norm_num) hM3
      have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
      have hsq_le : (Real.log (3 : ℝ)) ^ 2 ≤ (Real.log (M : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog3_nn hlog3_le_M 2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.mul_zero, Nat.cast_one, Real.log_one, zero_div, Nat.mul_one]
      norm_num1
      nlinarith [sq_nonneg (Real.log (3 : ℝ) - 2 / 3)]
    · have hK2 : 2 ≤ K := by omega
      obtain ⟨m, hm⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
      rw [hm]
      have hsplit :
          (∑ j ∈ Finset.range (m + 2 + 1), Real.log ((2 * j + 1 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) =
          Real.log (3 : ℝ) / 3 + Real.log (5 : ℝ) / 5 +
            ∑ i ∈ Finset.range m, Real.log ((2 * (i + 3) + 1 : ℕ) : ℝ) / ((2 * (i + 3) + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ' _ (m + 2), Finset.sum_range_succ' _ (m + 1),
          Finset.sum_range_succ' _ m]
        simp only [Nat.mul_zero, zero_add, Nat.cast_one, Real.log_one, zero_div, add_zero]
        have hc :
            (∑ k ∈ Finset.range m,
              Real.log ((2 * (k + 1 + 1 + 1) + 1 : ℕ) : ℝ) / ((2 * (k + 1 + 1 + 1) + 1 : ℕ) : ℝ)) =
            ∑ i ∈ Finset.range m, Real.log ((2 * (i + 3) + 1 : ℕ) : ℝ) / ((2 * (i + 3) + 1 : ℕ) : ℝ) := rfl
        rw [hc]
        norm_num1
        ring
      rw [hsplit]
      have htel :
          (∑ i ∈ Finset.range m, Real.log ((2 * (i + 3) + 1 : ℕ) : ℝ) / ((2 * (i + 3) + 1 : ℕ) : ℝ)) ≤
          ∑ i ∈ Finset.range m,
            (1 / 4 : ℝ) * (G ((2 * (i + 3) + 1 : ℕ) : ℝ) - G ((2 * (i + 2) + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hstep := log_div_odd_step (j := i + 3) (by omega)
        have hsub : 2 * (i + 3) - 1 = 2 * (i + 2) + 1 := by omega
        rw [hsub] at hstep
        exact hstep
      have hsum_G :
          (∑ i ∈ Finset.range m,
            (1 / 4 : ℝ) * (G ((2 * (i + 3) + 1 : ℕ) : ℝ) - G ((2 * (i + 2) + 1 : ℕ) : ℝ))) =
          (1 / 4 : ℝ) * (G ((2 * (m + 2) + 1 : ℕ) : ℝ) - G (5 : ℝ)) := by
        rw [← Finset.mul_sum]
        have hs := Finset.sum_range_sub (fun i => G ((2 * (i + 2) + 1 : ℕ) : ℝ)) m
        have hcongr :
            (∑ i ∈ Finset.range m, (G ((2 * (i + 3) + 1 : ℕ) : ℝ) - G ((2 * (i + 2) + 1 : ℕ) : ℝ))) =
            ∑ i ∈ Finset.range m, (G ((2 * (i + 1 + 2) + 1 : ℕ) : ℝ) - G ((2 * (i + 2) + 1 : ℕ) : ℝ)) := rfl
        rw [hcongr, hs]
        norm_num
      have htop_le : ((2 * (m + 2) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        have : 2 * (m + 2) + 1 ≤ M := by omega
        exact_mod_cast this
      have htop_pos : (0 : ℝ) < ((2 * (m + 2) + 1 : ℕ) : ℝ) := by positivity
      have hG_top : G ((2 * (m + 2) + 1 : ℕ) : ℝ) ≤ (Real.log (M : ℝ)) ^ 2 := by
        dsimp [G]
        have hlog_le : Real.log ((2 * (m + 2) + 1 : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
          Real.log_le_log htop_pos htop_le
        have h1_le : (1 : ℝ) ≤ ((2 * (m + 2) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ 2 * (m + 2) + 1)
        have hlog_nn : 0 ≤ Real.log ((2 * (m + 2) + 1 : ℕ) : ℝ) :=
          Real.log_nonneg h1_le
        have hsq : (Real.log ((2 * (m + 2) + 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.log (M : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog_le 2
        have hdiv_pos : 0 ≤ 2 / ((2 * (m + 2) + 1 : ℕ) : ℝ) := by positivity
        linarith
      have hG5 : G (5 : ℝ) = (Real.log (5 : ℝ)) ^ 2 - 2 / 5 := rfl
      have hl3 := log_three_le
      have hl5 := log_five_ge
      have hquad5 : (8 / 5 : ℝ) ^ 2 * (1 / 4) - (8 / 5) / 5 ≤
          (Real.log (5 : ℝ)) ^ 2 * (1 / 4) - Real.log (5 : ℝ) / 5 := by
        nlinarith [hl5]
      linarith

end AuxTotientInnerTelescoping

open Finset AuxTotientInnerTelescoping in
open scoped BigOperators in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro D e he1 heD
  set M := D / e
  have hM1 : 1 ≤ M := Nat.div_pos heD he1
  have hsplit :
      (∑ f ∈ (Finset.Icc 1 M).filter Odd, (Real.log (e : ℝ) + Real.log (f : ℝ)) / (f : ℝ)) =
      Real.log (e : ℝ) * (∑ f ∈ (Finset.Icc 1 M).filter Odd, (1 : ℝ) / (f : ℝ)) +
        (∑ f ∈ (Finset.Icc 1 M).filter Odd, Real.log (f : ℝ) / (f : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    ring
  rw [hsplit]
  have he_nn : 0 ≤ Real.log (e : ℝ) := Real.log_nonneg (by exact_mod_cast he1)
  have h1 := sum_inv_odd_le hM1
  have h2 := sum_log_div_odd_le hM1
  have hM_le_div : (M : ℝ) ≤ (D : ℝ) / (e : ℝ) := by
    have hmul : M * e ≤ D := Nat.div_mul_le_self D e
    have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
    rw [le_div_iff₀ he_pos]
    exact_mod_cast hmul
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (he1.trans heD)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (D : ℝ) - Real.log (e : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast hM1) hM_le_div
    rwa [Real.log_div hD_pos.ne' he_pos.ne'] at h
  have hsqM_le : (Real.log (M : ℝ)) ^ 2 ≤ (Real.log (D : ℝ) - Real.log (e : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlogM_nn hlogM_le 2
  have hmul_e :
      Real.log (e : ℝ) * (∑ f ∈ (Finset.Icc 1 M).filter Odd, (1 : ℝ) / (f : ℝ)) ≤
      Real.log (e : ℝ) * ((1 / 2 : ℝ) * (Real.log (D : ℝ) - Real.log (e : ℝ)) + 1) := by
    refine mul_le_mul_of_nonneg_left ?_ he_nn
    linarith
  nlinarith
