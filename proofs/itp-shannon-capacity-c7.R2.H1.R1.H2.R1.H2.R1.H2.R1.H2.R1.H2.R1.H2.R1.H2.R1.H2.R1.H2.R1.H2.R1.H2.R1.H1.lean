import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace Wave22A.Proof
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section

private abbrev Word (n : ℕ) := Fin n → Fin 7

private def cosPi7 : ℝ := Real.cos (Real.pi / 7)
private def beta : ℝ := 1 / (2 * cosPi7)
private def tParam : ℝ := 1 / (2 * (1 + cosPi7))

private theorem cosPi7_pos : 0 < cosPi7 := by
  unfold cosPi7
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem one_add_two_beta_pos : 0 < 1 + 2 * beta := by
  have hc := cosPi7_pos
  have hb : 0 < beta := by unfold beta; positivity
  linarith

private theorem beta_half_lt_one : 1 / 2 < beta ∧ beta < 1 := by
  have hpi := Real.pi_pos
  have hc_lt1 : cosPi7 < 1 := by
    unfold cosPi7
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := Real.pi / 7)
      le_rfl (by linarith) (by linarith)
  have hc_gt_half : (1 / 2 : ℝ) < cosPi7 := by
    unfold cosPi7
    simpa [Real.cos_pi_div_three] using Real.cos_lt_cos_of_nonneg_of_le_pi
      (x := Real.pi / 7) (y := Real.pi / 3) (by linarith) (by linarith) (by linarith)
  have hcpos := cosPi7_pos
  unfold beta
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith

private theorem t_mul_scale : tParam * (1 + 2 * beta) = beta := by
  have hc := ne_of_gt cosPi7_pos
  have h1c : 1 + cosPi7 ≠ 0 := by linarith [cosPi7_pos]
  unfold tParam beta
  field_simp [hc, h1c]
  ring

private theorem one_sub_two_t_mul_scale : (1 - 2 * tParam) * (1 + 2 * beta) = 1 := by
  have hc := ne_of_gt cosPi7_pos
  have h1c : 1 + cosPi7 ≠ 0 := by linarith [cosPi7_pos]
  unfold tParam beta
  field_simp [hc, h1c]
  ring

private def K (s : ℝ) {n : ℕ} (x a : Word n) : ℝ :=
  ∏ i, ((if a i = x i then 1 - 2 * s else 0) +
    (if a i = x i + 1 then s else 0) + (if a i = x i - 1 then s else 0))

private def K2 (s : ℝ) {n : ℕ} (x a : Word n) : ℝ :=
  ∏ i, if a i = x i then 1 - 2 * s else if a i = x i + 1 ∨ a i = x i - 1 then s else 0

private theorem K_eq_K2 (s : ℝ) {n : ℕ} (x a : Word n) : K s x a = K2 s x a := by
  unfold K K2
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : ∀ u : Fin 7, u ≠ u + 1 ∧ u ≠ u - 1 ∧ u + 1 ≠ u - 1 := by decide
  have hu := h (x i)
  by_cases h0 : a i = x i
  · rw [h0]; simp [hu.1, hu.2.1]
  · by_cases h1 : a i = x i + 1
    · rw [h1]; simp [hu.1.symm, hu.2.2]
    · by_cases h2 : a i = x i - 1
      · rw [h2]; simp [hu.2.1.symm, hu.2.2.symm]
      · simp [h0, h1, h2]

private def Klov1 (x a : Fin 7) : ℝ :=
  (if a = x then 1 else 0) + (if a = x + 1 then beta else 0) + (if a = x - 1 then beta else 0)

private def Klov {n : ℕ} (x a : Word n) : ℝ := ∏ i, Klov1 (x i) (a i)

private theorem scale_K_eq_Klov {n : ℕ} (y a : Word n) :
    (1 + 2 * beta) ^ n * K tParam y a = Klov y a := by
  unfold K Klov Klov1
  have hpow : (1 + 2 * beta) ^ n = ∏ _i : Fin n, (1 + 2 * beta) := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h1 := one_sub_two_t_mul_scale
  have h2 := t_mul_scale
  have hne : ∀ x : Fin 7, x ≠ x + 1 ∧ x ≠ x - 1 ∧ x + 1 ≠ x - 1 := by decide
  obtain ⟨h01, h02, h12⟩ := hne (y i)
  rcases eq_or_ne (a i) (y i) with ha0 | ha0
  · rw [ha0]; simp [h01, h02]; linarith
  · rcases eq_or_ne (a i) (y i + 1) with ha1 | ha1
    · rw [ha1]; simp [h01.symm, h12]; linarith
    · rcases eq_or_ne (a i) (y i - 1) with ha2 | ha2
      · rw [ha2]; simp [h02.symm, h12.symm]; linarith
      · simp [ha0, ha1, ha2]

private theorem Klov1_self (x : Fin 7) : Klov1 x x = 1 := by
  have h1 : x ≠ x + 1 := by revert x; decide
  have h2 : x ≠ x - 1 := by revert x; decide
  unfold Klov1; simp [h1, h2]

private theorem Klov1_shift_add_one (x : Fin 7) : Klov1 (x + 1) x = beta := by
  have h1 : x ≠ x + 1 := by revert x; decide
  have h2 : x = x + 1 - 1 := by simp
  have h3 : x ≠ x + 1 + 1 := by revert x; decide
  unfold Klov1; simp [h1, h2.symm, h3]

private theorem Klov1_shift_sub_one (x : Fin 7) : Klov1 (x - 1) x = beta := by
  have h1 : x ≠ x - 1 := by revert x; decide
  have h2 : x = x - 1 + 1 := by simp
  have h3 : x ≠ x - 1 - 1 := by revert x; decide
  unfold Klov1; simp [h1, h2.symm, h3]

private theorem sum_Klov1_eq (x : Fin 7) : ∑ a : Fin 7, Klov1 x a = 1 + 2 * beta := by
  unfold Klov1
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem sum_Klov_eq {n : ℕ} (y : Word n) : ∑ a : Word n, Klov y a = (1 + 2 * beta) ^ n := by
  unfold Klov
  rw [← Fintype.prod_sum (fun i (b : Fin 7) => Klov1 (y i) b)]
  simp_rw [sum_Klov1_eq]
  simp

private def eig1 (k : Fin 7) : ℝ := 1 + 2 * beta * Real.cos (2 * Real.pi * (k : ℕ) / 7)

private theorem eig1_bounds (k : Fin 7) : 0 ≤ eig1 k ∧ eig1 k ≤ 1 + 2 * beta := by
  have hpi := Real.pi_pos
  have hb0 : 0 ≤ beta := by unfold beta; have := cosPi7_pos; positivity
  unfold eig1
  constructor
  · have hcos_ge : -cosPi7 ≤ Real.cos (2 * Real.pi * (k : ℕ) / 7) := by
      have hcp : 0 < Real.cos (Real.pi / 7) := cosPi7_pos
      unfold cosPi7
      rcases k with ⟨k, hk⟩
      interval_cases k
      · have h0 : Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) / 7) = 1 := by simp
        rw [h0]; linarith [hcp]
      · push_cast
        have hpos : 0 ≤ Real.cos (2 * Real.pi * 1 / 7) :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
        linarith [hcp]
      · have harg : (2 * Real.pi * 2 / 7 : ℝ) = Real.pi - 3 * Real.pi / 7 := by ring
        dsimp; rw [harg, Real.cos_pi_sub]
        have hle := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / 7) (y := 3 * Real.pi / 7)
          (by linarith) (by linarith) (by linarith)
        linarith
      · have harg : (2 * Real.pi * 3 / 7 : ℝ) = Real.pi - Real.pi / 7 := by ring
        dsimp; rw [harg, Real.cos_pi_sub]
      · have harg : (2 * Real.pi * 4 / 7 : ℝ) = Real.pi + Real.pi / 7 := by ring
        dsimp; rw [harg, Real.cos_add, Real.cos_pi, Real.sin_pi]; ring_nf; linarith
      · have harg : (2 * Real.pi * 5 / 7 : ℝ) = 2 * Real.pi - 2 * Real.pi * 2 / 7 := by ring
        dsimp; rw [harg, Real.cos_two_pi_sub]
        have harg2 : (2 * Real.pi * 2 / 7 : ℝ) = Real.pi - 3 * Real.pi / 7 := by ring
        rw [harg2, Real.cos_pi_sub]
        have hle := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / 7) (y := 3 * Real.pi / 7)
          (by linarith) (by linarith) (by linarith)
        linarith
      · have harg : (2 * Real.pi * 6 / 7 : ℝ) = 2 * Real.pi - 2 * Real.pi * 1 / 7 := by ring
        dsimp; rw [harg, Real.cos_two_pi_sub]
        have hpos : 0 ≤ Real.cos (2 * Real.pi * 1 / 7) :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
        linarith [hcp]
    have hmul : -(2 * beta * cosPi7) ≤ 2 * beta * Real.cos (2 * Real.pi * (k : ℕ) / 7) := by
      have := mul_le_mul_of_nonneg_left hcos_ge (by linarith : 0 ≤ 2 * beta)
      linarith
    have hbc : 2 * beta * cosPi7 = 1 := by
      unfold beta; have hc := ne_of_gt cosPi7_pos; field_simp [hc]
    linarith
  · have hle := mul_le_of_le_one_right (by linarith : 0 ≤ 2 * beta) (Real.cos_le_one (2 * Real.pi * (k : ℕ) / 7))
    linarith

private def zeta7 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

private theorem zeta7_pow_seven : zeta7 ^ 7 = 1 := by
  unfold zeta7
  rw [← Complex.exp_nat_mul]
  have h : ((7 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 7) = 2 * Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private theorem zeta7_pow_mod (m n : ℕ) (h : m % 7 = n % 7) : zeta7 ^ m = zeta7 ^ n := by
  have hm : zeta7 ^ m = zeta7 ^ (m % 7) := by
    conv_lhs => rw [← Nat.div_add_mod m 7, pow_add, pow_mul, zeta7_pow_seven, one_pow, one_mul]
  have hn : zeta7 ^ n = zeta7 ^ (n % 7) := by
    conv_lhs => rw [← Nat.div_add_mod n 7, pow_add, pow_mul, zeta7_pow_seven, one_pow, one_mul]
  rw [hm, hn, h]

private theorem zeta7_pow_re (d : ℕ) : (zeta7 ^ d).re = Real.cos (2 * Real.pi * d / 7) := by
  unfold zeta7
  rw [← Complex.exp_nat_mul]
  have harg : ((d : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 7) =
      (((2 * Real.pi * (d : ℝ) / 7 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private theorem zeta7_sum_fin7 (d : Fin 7) :
    ∑ k : Fin 7, zeta7 ^ ((k : ℕ) * (d : ℕ)) = if d = 0 then (7 : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd; simp
  · rw [if_neg hd]
    have hpow : ∀ k : Fin 7, zeta7 ^ ((k : ℕ) * (d : ℕ)) = (zeta7 ^ (d : ℕ)) ^ (k : ℕ) := by
      intro k; rw [← pow_mul, mul_comm]
    simp_rw [hpow]
    have hgeom : (zeta7 ^ (d : ℕ) - 1) * ∑ k : Fin 7, (zeta7 ^ (d : ℕ)) ^ (k : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (zeta7 ^ (d : ℕ)) ^ k)]
      rw [mul_comm, geom_sum_mul (zeta7 ^ (d : ℕ)) 7]
      rw [← pow_mul, mul_comm (d : ℕ) 7, pow_mul, zeta7_pow_seven, one_pow, sub_self]
    have hne : zeta7 ^ (d : ℕ) - 1 ≠ 0 := by
      intro heq
      have h1 : zeta7 ^ (d : ℕ) = 1 := sub_eq_zero.mp heq
      have hre : (zeta7 ^ (d : ℕ)).re = 1 := by rw [h1]; simp
      rw [zeta7_pow_re] at hre
      have hpi := Real.pi_pos
      have hlt : Real.cos (2 * Real.pi * (d : ℕ) / 7) < 1 := by
        rcases d with ⟨d, hd7⟩
        interval_cases d
        · exact absurd rfl hd
        · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * 1 / 7) le_rfl (by linarith) (by linarith)
        · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * 2 / 7) le_rfl (by linarith) (by linarith)
        · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * 3 / 7) le_rfl (by linarith) (by linarith)
        · have harg : (2 * Real.pi * 4 / 7 : ℝ) = 2 * Real.pi - 2 * Real.pi * 3 / 7 := by ring
          dsimp; rw [harg, Real.cos_two_pi_sub]
          simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * 3 / 7) le_rfl (by linarith) (by linarith)
        · have harg : (2 * Real.pi * 5 / 7 : ℝ) = 2 * Real.pi - 2 * Real.pi * 2 / 7 := by ring
          dsimp; rw [harg, Real.cos_two_pi_sub]
          simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * 2 / 7) le_rfl (by linarith) (by linarith)
        · have harg : (2 * Real.pi * 6 / 7 : ℝ) = 2 * Real.pi - 2 * Real.pi * 1 / 7 := by ring
          dsimp; rw [harg, Real.cos_two_pi_sub]
          simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * 1 / 7) le_rfl (by linarith) (by linarith)
      linarith
    exact (mul_eq_zero.mp hgeom).resolve_left hne

private theorem norm_zeta7 : ‖zeta7‖ = 1 := by
  unfold zeta7
  have h : 2 * Real.pi * Complex.I / 7 = ((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem zeta7_pow_ne_zero (m : ℕ) : zeta7 ^ m ≠ 0 := by
  unfold zeta7; rw [← Complex.exp_nat_mul]; exact Complex.exp_ne_zero _

private theorem star_zeta7_pow (m : ℕ) : star (zeta7 ^ m) = zeta7 ^ (6 * m) := by
  have h1 : zeta7 ^ m * star (zeta7 ^ m) = 1 := by
    have hn : ‖zeta7 ^ m‖ = 1 := by simp [norm_zeta7]
    have hmc := Complex.mul_conj' (zeta7 ^ m)
    rw [hn] at hmc
    simpa [Complex.star_def] using hmc
  have h2 : zeta7 ^ m * zeta7 ^ (6 * m) = 1 := by
    rw [← pow_add, show m + 6 * m = 7 * m by ring, pow_mul, zeta7_pow_seven, one_pow]
  exact mul_left_cancel₀ (zeta7_pow_ne_zero m) (h1.trans h2.symm)

private theorem eig1_eq_zeta (k : Fin 7) :
    (eig1 k : ℂ) = 1 + (beta : ℂ) * (zeta7 ^ (k : ℕ) + zeta7 ^ (6 * (k : ℕ))) := by
  rw [← star_zeta7_pow (k : ℕ)]
  have hadd : zeta7 ^ (k : ℕ) + star (zeta7 ^ (k : ℕ)) = (((2 * (zeta7 ^ (k : ℕ)).re : ℝ) : ℂ)) := by
    simpa [Complex.star_def] using Complex.add_conj (zeta7 ^ (k : ℕ))
  rw [hadd, zeta7_pow_re]
  unfold eig1; push_cast; ring

private theorem Klov1_fourier (x a : Fin 7) :
    (Klov1 x a : ℂ) = (1 / 7 : ℂ) *
      ∑ k : Fin 7, (eig1 k : ℂ) * (zeta7 ^ ((k : ℕ) * (a : ℕ)) * star (zeta7 ^ ((k : ℕ) * (x : ℕ)))) := by
  have hm0 : ((a : ℕ) + 6 * (x : ℕ)) % 7 = ((a - x : Fin 7) : ℕ) % 7 := by revert x a; decide
  have hm1 : (1 + ((a - x : Fin 7) : ℕ)) % 7 = ((a - (x - 1) : Fin 7) : ℕ) % 7 := by revert x a; decide
  have hm2 : (6 + ((a - x : Fin 7) : ℕ)) % 7 = ((a - (x + 1) : Fin 7) : ℕ) % 7 := by revert x a; decide
  have hterm (k : Fin 7) :
      (eig1 k : ℂ) * (zeta7 ^ ((k : ℕ) * (a : ℕ)) * star (zeta7 ^ ((k : ℕ) * (x : ℕ)))) =
      zeta7 ^ ((k : ℕ) * ((a - x : Fin 7) : ℕ)) +
      (beta : ℂ) * zeta7 ^ ((k : ℕ) * ((a - (x - 1) : Fin 7) : ℕ)) +
      (beta : ℂ) * zeta7 ^ ((k : ℕ) * ((a - (x + 1) : Fin 7) : ℕ)) := by
    rw [eig1_eq_zeta, star_zeta7_pow]
    have hpow0 : zeta7 ^ ((k : ℕ) * (a : ℕ)) * zeta7 ^ (6 * ((k : ℕ) * (x : ℕ))) =
        zeta7 ^ ((k : ℕ) * ((a - x : Fin 7) : ℕ)) := by
      rw [← pow_add]; apply zeta7_pow_mod
      have harg : (k : ℕ) * (a : ℕ) + 6 * ((k : ℕ) * (x : ℕ)) = (k : ℕ) * ((a : ℕ) + 6 * (x : ℕ)) := by ring
      rw [harg, Nat.mul_mod, hm0, ← Nat.mul_mod]
    have hpow1 : zeta7 ^ (k : ℕ) * zeta7 ^ ((k : ℕ) * ((a - x : Fin 7) : ℕ)) =
        zeta7 ^ ((k : ℕ) * ((a - (x - 1) : Fin 7) : ℕ)) := by
      rw [← pow_add]; apply zeta7_pow_mod
      have harg : (k : ℕ) + (k : ℕ) * ((a - x : Fin 7) : ℕ) = (k : ℕ) * (1 + ((a - x : Fin 7) : ℕ)) := by ring
      rw [harg, Nat.mul_mod, hm1, ← Nat.mul_mod]
    have hpow2 : zeta7 ^ (6 * (k : ℕ)) * zeta7 ^ ((k : ℕ) * ((a - x : Fin 7) : ℕ)) =
        zeta7 ^ ((k : ℕ) * ((a - (x + 1) : Fin 7) : ℕ)) := by
      rw [← pow_add]; apply zeta7_pow_mod
      have harg : 6 * (k : ℕ) + (k : ℕ) * ((a - x : Fin 7) : ℕ) = (k : ℕ) * (6 + ((a - x : Fin 7) : ℕ)) := by ring
      rw [harg, Nat.mul_mod, hm2, ← Nat.mul_mod]
    calc
      (1 + (beta : ℂ) * (zeta7 ^ (k : ℕ) + zeta7 ^ (6 * (k : ℕ)))) *
          (zeta7 ^ ((k : ℕ) * (a : ℕ)) * zeta7 ^ (6 * ((k : ℕ) * (x : ℕ))))
        = zeta7 ^ ((k : ℕ) * (a : ℕ)) * zeta7 ^ (6 * ((k : ℕ) * (x : ℕ))) +
          (beta : ℂ) * (zeta7 ^ (k : ℕ) * (zeta7 ^ ((k : ℕ) * (a : ℕ)) * zeta7 ^ (6 * ((k : ℕ) * (x : ℕ))))) +
          (beta : ℂ) * (zeta7 ^ (6 * (k : ℕ)) * (zeta7 ^ ((k : ℕ) * (a : ℕ)) * zeta7 ^ (6 * ((k : ℕ) * (x : ℕ))))) := by ring
      _ = zeta7 ^ ((k : ℕ) * ((a - x : Fin 7) : ℕ)) +
          (beta : ℂ) * zeta7 ^ ((k : ℕ) * ((a - (x - 1) : Fin 7) : ℕ)) +
          (beta : ℂ) * zeta7 ^ ((k : ℕ) * ((a - (x + 1) : Fin 7) : ℕ)) := by rw [hpow0, hpow1, hpow2]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [zeta7_sum_fin7 (a - x), zeta7_sum_fin7 (a - (x - 1)), zeta7_sum_fin7 (a - (x + 1))]
  simp only [sub_eq_zero]
  unfold Klov1
  split_ifs <;> push_cast <;> ring

private def eig {n : ℕ} (c : Word n) : ℝ := ∏ i : Fin n, eig1 (c i)

private theorem eig_bounds {n : ℕ} (c : Word n) : 0 ≤ eig c ∧ eig c ≤ (1 + 2 * beta) ^ n := by
  refine ⟨Finset.prod_nonneg (fun i _ => (eig1_bounds (c i)).1), ?_⟩
  calc
    eig c = ∏ i : Fin n, eig1 (c i) := rfl
    _ ≤ ∏ _i : Fin n, (1 + 2 * beta) :=
      Finset.prod_le_prod (fun i _ => (eig1_bounds (c i)).1) (fun i _ => (eig1_bounds (c i)).2)
    _ = (1 + 2 * beta) ^ n := by simp

private def chi {n : ℕ} (c x : Word n) : ℂ :=
  ∏ i : Fin n, zeta7 ^ ((c i : ℕ) * (x i : ℕ))

private theorem star_chi {n : ℕ} (c x : Word n) :
    star (chi c x) = ∏ i : Fin n, star (zeta7 ^ ((c i : ℕ) * (x i : ℕ))) := by
  unfold chi; exact map_prod (starRingEnd ℂ) (fun i => zeta7 ^ ((c i : ℕ) * (x i : ℕ))) Finset.univ

private theorem Klov_fourier {n : ℕ} (x a : Word n) :
    (Klov x a : ℂ) = (1 / 7 : ℂ) ^ n * ∑ c : Word n, (eig c : ℂ) * chi c a * star (chi c x) := by
  unfold Klov
  rw [Complex.ofReal_prod]
  simp_rw [Klov1_fourier]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  unfold eig; rw [star_chi, Complex.ofReal_prod]; unfold chi
  simp_rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _; ring

private theorem chi_ortho {n : ℕ} (c1 c2 : Word n) :
    ∑ a : Word n, chi c1 a * star (chi c2 a) = if c1 = c2 then (7 : ℂ) ^ n else 0 := by
  have hterm (a : Word n) :
      chi c1 a * star (chi c2 a) =
      ∏ i : Fin n, (zeta7 ^ ((c1 i : ℕ) * (a i : ℕ)) * star (zeta7 ^ ((c2 i : ℕ) * (a i : ℕ)))) := by
    rw [star_chi]; unfold chi; rw [← Finset.prod_mul_distrib]
  simp_rw [hterm, ← Fintype.prod_sum (fun i (k : Fin 7) =>
    zeta7 ^ ((c1 i : ℕ) * (k : ℕ)) * star (zeta7 ^ ((c2 i : ℕ) * (k : ℕ))))]
  have hinner (i : Fin n) :
      (∑ k : Fin 7, zeta7 ^ ((c1 i : ℕ) * (k : ℕ)) * star (zeta7 ^ ((c2 i : ℕ) * (k : ℕ)))) =
      if c1 i = c2 i then (7 : ℂ) else 0 := by
    have hpt (k : Fin 7) :
        zeta7 ^ ((c1 i : ℕ) * (k : ℕ)) * star (zeta7 ^ ((c2 i : ℕ) * (k : ℕ))) =
        zeta7 ^ ((k : ℕ) * ((c1 i - c2 i : Fin 7) : ℕ)) := by
      rw [star_zeta7_pow, ← pow_add]
      apply zeta7_pow_mod
      have hm : ∀ x y k : Fin 7, ((x : ℕ) * (k : ℕ) + 6 * ((y : ℕ) * (k : ℕ))) % 7 =
          ((k : ℕ) * ((x - y : Fin 7) : ℕ)) % 7 := by
        intro x y k; revert x y k; decide
      exact hm (c1 i) (c2 i) k
    simp_rw [hpt]
    rw [zeta7_sum_fin7 (c1 i - c2 i)]
    simp only [sub_eq_zero]
  simp_rw [hinner]
  by_cases hc : c1 = c2
  · subst hc; simp
  · rw [if_neg hc]
    have hne : ∃ i, c1 i ≠ c2 i := by by_contra hall; push Not at hall; exact hc (funext hall)
    rcases hne with ⟨i0, hi0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)

private def uhat {n : ℕ} (u : Word n → ℝ) (c : Word n) : ℂ :=
  ∑ x : Word n, (u x : ℂ) * star (chi c x)

private theorem klov_quad_parseval {n : ℕ} (u : Word n → ℝ) :
    ∑ a : Word n, (∑ x : Word n, u x * Klov x a) ^ 2 =
      (1 / 7 : ℝ) ^ n * ∑ c : Word n, (eig c) ^ 2 * Complex.normSq (uhat u c) := by
  have hlin (a : Word n) :
      ((∑ x : Word n, u x * Klov x a : ℝ) : ℂ) =
      (1 / 7 : ℂ) ^ n * ∑ c : Word n, (eig c : ℂ) * uhat u c * chi c a := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    simp_rw [Klov_fourier]
    have hswap : ∀ x : Word n,
        (u x : ℂ) * ((1 / 7 : ℂ) ^ n * ∑ c : Word n, (eig c : ℂ) * chi c a * star (chi c x)) =
        (1 / 7 : ℂ) ^ n * ∑ c : Word n, ((u x : ℂ) * star (chi c x)) * ((eig c : ℂ) * chi c a) := by
      intro x; rw [mul_left_comm (u x : ℂ) ((1 / 7 : ℂ) ^ n), Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro c _; ring
    simp_rw [hswap, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    have hx : (eig c : ℂ) * uhat u c * chi c a =
        ∑ x : Word n, (u x : ℂ) * star (chi c x) * ((eig c : ℂ) * chi c a) := by
      unfold uhat; rw [mul_comm (eig c : ℂ), Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _; ring
    exact hx.symm
  have hstar_sum (a : Word n) :
      star ((∑ x : Word n, u x * Klov x a : ℝ) : ℂ) =
      (1 / 7 : ℂ) ^ n * ∑ c : Word n, (eig c : ℂ) * star (uhat u c) * star (chi c a) := by
    rw [hlin a]
    simp only [star_mul, star_sum, star_pow, Complex.star_def, map_div₀, map_one, map_ofNat,
      Complex.conj_ofReal]
    rw [mul_comm _ ((1 / 7 : ℂ) ^ n)]
    congr 1; apply Finset.sum_congr rfl; intro c _; ring
  have hc_eq :
      ((∑ a : Word n, (∑ x : Word n, u x * Klov x a) ^ 2 : ℝ) : ℂ) =
      (((1 / 7 : ℝ) ^ n * ∑ c : Word n, (eig c) ^ 2 * Complex.normSq (uhat u c) : ℝ) : ℂ) := by
    have hlhs :
        ((∑ a : Word n, (∑ x : Word n, u x * Klov x a) ^ 2 : ℝ) : ℂ) =
        ∑ a : Word n, ((∑ x : Word n, u x * Klov x a : ℝ) : ℂ) *
          star ((∑ x : Word n, u x * Klov x a : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro a _; simp [sq]
    rw [hlhs]; simp_rw [hstar_sum, hlin]
    have hprod :
        ∑ a : Word n,
          ((1 / 7 : ℂ) ^ n * ∑ c : Word n, (eig c : ℂ) * uhat u c * chi c a) *
          ((1 / 7 : ℂ) ^ n * ∑ c' : Word n, (eig c' : ℂ) * star (uhat u c') * star (chi c' a))
        = (1 / 7 : ℂ) ^ n * (1 / 7 : ℂ) ^ n *
          ∑ c : Word n, ∑ c' : Word n,
            ((eig c : ℂ) * (eig c' : ℂ) * uhat u c * star (uhat u c')) *
              ∑ a : Word n, chi c a * star (chi c' a) := by
      have hp1 : ∀ a : Word n,
          ((1 / 7 : ℂ) ^ n * ∑ c : Word n, (eig c : ℂ) * uhat u c * chi c a) *
          ((1 / 7 : ℂ) ^ n * ∑ c' : Word n, (eig c' : ℂ) * star (uhat u c') * star (chi c' a)) =
          (1 / 7 : ℂ) ^ n * (1 / 7 : ℂ) ^ n *
            ∑ c : Word n, ∑ c' : Word n,
              ((eig c : ℂ) * (eig c' : ℂ) * uhat u c * star (uhat u c')) * (chi c a * star (chi c' a)) := by
        intro a
        have hm1 : ((1 / 7 : ℂ) ^ n * ∑ c : Word n, (eig c : ℂ) * uhat u c * chi c a) *
            ((1 / 7 : ℂ) ^ n * ∑ c' : Word n, (eig c' : ℂ) * star (uhat u c') * star (chi c' a)) =
            (1 / 7 : ℂ) ^ n * (1 / 7 : ℂ) ^ n *
              ((∑ c : Word n, (eig c : ℂ) * uhat u c * chi c a) *
               ∑ c' : Word n, (eig c' : ℂ) * star (uhat u c') * star (chi c' a)) := by ring
        rw [hm1]; congr 1; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c' _; ring
      simp_rw [hp1, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c' _; rw [← Finset.mul_sum]
    rw [hprod]
    simp_rw [chi_ortho]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsq : ∀ c : Word n, uhat u c * star (uhat u c) = (Complex.normSq (uhat u c) : ℂ) := by
      intro c; simpa [mul_comm, Complex.star_def] using (Complex.mul_conj (uhat u c))
    have hconst : (1 / 7 : ℂ) ^ n * (1 / 7 : ℂ) ^ n * (7 : ℂ) ^ n = (1 / 7 : ℂ) ^ n := by
      have h7 : ((1 / 7 : ℂ) ^ n * (7 : ℂ) ^ n) = 1 := by rw [← mul_pow]; norm_num
      calc
        (1 / 7 : ℂ) ^ n * (1 / 7 : ℂ) ^ n * (7 : ℂ) ^ n =
            (1 / 7 : ℂ) ^ n * ((1 / 7 : ℂ) ^ n * (7 : ℂ) ^ n) := by ring
        _ = (1 / 7 : ℂ) ^ n := by rw [h7, mul_one]
    have hrhs_c : (((1 / 7 : ℝ) ^ n * ∑ c : Word n, (eig c) ^ 2 * Complex.normSq (uhat u c) : ℝ) : ℂ) =
        (1 / 7 : ℂ) ^ n * ∑ c : Word n, (((eig c) ^ 2 * Complex.normSq (uhat u c) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hrhs_c]
    calc
      (1 / 7 : ℂ) ^ n * (1 / 7 : ℂ) ^ n * ∑ c : Word n, (eig c : ℂ) * (eig c : ℂ) * uhat u c * star (uhat u c) * (7 : ℂ) ^ n
        = ((1 / 7 : ℂ) ^ n * (1 / 7 : ℂ) ^ n * (7 : ℂ) ^ n) *
            ∑ c : Word n, ((eig c : ℂ) ^ 2 * (uhat u c * star (uhat u c))) := by
          rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
      _ = (1 / 7 : ℂ) ^ n * ∑ c : Word n, (((eig c) ^ 2 * Complex.normSq (uhat u c) : ℝ) : ℂ) := by
          rw [hconst]; congr 1; apply Finset.sum_congr rfl; intro c _; rw [hsq c]; push_cast; ring
  exact Complex.ofReal_injective hc_eq

private theorem klov_bilin_parseval {n : ℕ} (u : Word n → ℝ) :
    ∑ x : Word n, ∑ y : Word n, Klov x y * u x * u y =
      (1 / 7 : ℝ) ^ n * ∑ c : Word n, eig c * Complex.normSq (uhat u c) := by
  have hc_eq :
      ((∑ x : Word n, ∑ y : Word n, Klov x y * u x * u y : ℝ) : ℂ) =
      (((1 / 7 : ℝ) ^ n * ∑ c : Word n, eig c * Complex.normSq (uhat u c) : ℝ) : ℂ) := by
    have hsub : ∀ x y : Word n, ((Klov x y * u x * u y : ℝ) : ℂ) =
        (1 / 7 : ℂ) ^ n * ∑ c : Word n, (eig c : ℂ) *
          (((u x : ℂ) * star (chi c x)) * ((u y : ℂ) * chi c y)) := by
      intro x y; simp only [Complex.ofReal_mul]
      rw [Klov_fourier x y, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _; ring
    simp only [Complex.ofReal_sum]; simp_rw [hsub]
    have hfac : (∑ x : Word n, ∑ y : Word n, (1 / 7 : ℂ) ^ n * ∑ c : Word n,
        (eig c : ℂ) * (((u x : ℂ) * star (chi c x)) * ((u y : ℂ) * chi c y))) =
      (1 / 7 : ℂ) ^ n * ∑ c : Word n, (eig c : ℂ) *
        ((∑ x : Word n, (u x : ℂ) * star (chi c x)) * (∑ y : Word n, (u y : ℂ) * chi c y)) := by
      simp_rw [← Finset.mul_sum]; congr 1
      have hcomm1 : (∑ x : Word n, ∑ c : Word n, ∑ y : Word n,
          (eig c : ℂ) * (((u x : ℂ) * star (chi c x)) * ((u y : ℂ) * chi c y))) =
          ∑ x : Word n, ∑ y : Word n, ∑ c : Word n,
          (eig c : ℂ) * (((u x : ℂ) * star (chi c x)) * ((u y : ℂ) * chi c y)) := by
        apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
      rw [← hcomm1, Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _
      have hf : ∀ x : Word n, (∑ y : Word n, (eig c : ℂ) * (((u x : ℂ) * star (chi c x)) * ((u y : ℂ) * chi c y))) =
          (eig c : ℂ) * ((u x : ℂ) * star (chi c x)) * (∑ y : Word n, (u y : ℂ) * chi c y) := by
        intro x; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
      simp_rw [hf, ← Finset.sum_mul]
      have hf2 : ∑ x : Word n, (eig c : ℂ) * ((u x : ℂ) * star (chi c x)) =
          (eig c : ℂ) * ∑ x : Word n, (u x : ℂ) * star (chi c x) := by rw [Finset.mul_sum]
      rw [hf2, mul_assoc]
    rw [hfac]
    have hrhs_c : (((1 / 7 : ℝ) ^ n * ∑ c : Word n, eig c * Complex.normSq (uhat u c) : ℝ) : ℂ) =
        (1 / 7 : ℂ) ^ n * ∑ c : Word n, ((eig c : ℂ) * (Complex.normSq (uhat u c) : ℂ)) := by push_cast; rfl
    rw [hrhs_c]; congr 1; apply Finset.sum_congr rfl; intro c _
    have hs1 : ∑ x : Word n, (u x : ℂ) * star (chi c x) = uhat u c := rfl
    have hs2 : ∑ y : Word n, (u y : ℂ) * chi c y = star (uhat u c) := by
      unfold uhat; rw [star_sum]; apply Finset.sum_congr rfl; intro y _; simp [Complex.conj_ofReal]
    rw [hs1, hs2]
    have hsq : uhat u c * star (uhat u c) = (Complex.normSq (uhat u c) : ℂ) := by
      simpa [mul_comm, Complex.star_def] using (Complex.mul_conj (uhat u c))
    rw [hsq]
  exact Complex.ofReal_injective hc_eq

private theorem klov_quad_le {n : ℕ} (u : Word n → ℝ) :
    ∑ a : Word n, (∑ x : Word n, u x * Klov x a) ^ 2 ≤
      (1 + 2 * beta) ^ n * ∑ x : Word n, ∑ y : Word n, Klov x y * u x * u y := by
  rw [klov_quad_parseval, klov_bilin_parseval]
  have h17 : 0 ≤ (1 / 7 : ℝ) ^ n := by positivity
  have hstep :
      (1 / 7 : ℝ) ^ n * ∑ c : Word n, (eig c) ^ 2 * Complex.normSq (uhat u c) ≤
      (1 / 7 : ℝ) ^ n * ∑ c : Word n, ((1 + 2 * beta) ^ n * eig c) * Complex.normSq (uhat u c) := by
    apply mul_le_mul_of_nonneg_left _ h17
    apply Finset.sum_le_sum; intro c _
    have ⟨hlo, hhi⟩ := eig_bounds c
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Complex.normSq_nonneg _)
  have hrhs :
      (1 / 7 : ℝ) ^ n * ∑ c : Word n, ((1 + 2 * beta) ^ n * eig c) * Complex.normSq (uhat u c) =
      (1 + 2 * beta) ^ n * ((1 / 7 : ℝ) ^ n * ∑ c : Word n, eig c * Complex.normSq (uhat u c)) := by
    have hlin : ∑ c : Word n, ((1 + 2 * beta) ^ n * eig c) * Complex.normSq (uhat u c) =
        (1 + 2 * beta) ^ n * ∑ c : Word n, eig c * Complex.normSq (uhat u c) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
    rw [hlin]; ring
  exact hstep.trans_eq hrhs

private theorem lovasz_coverage_variance {n : ℕ} (S : Finset (Word n))
    (hS : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → Klov y z = 0) :
    ∑ a : Word n, (∑ y ∈ S, Klov y a - 1) ^ 2 ≤
      (7 : ℝ) ^ n - (1 + 2 * beta) ^ n * (S.card : ℝ) := by
  let u : Word n → ℝ := fun x => if x ∈ S then 1 else 0
  have hUq (a : Word n) : ∑ x : Word n, u x * Klov x a = ∑ y ∈ S, Klov y a := by
    simp only [u, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have hQ : ∑ x : Word n, ∑ y : Word n, Klov x y * u x * u y = (S.card : ℝ) := by
    have h1 : ∀ x : Word n, (∑ y : Word n, Klov x y * u x * u y) = u x * ∑ y ∈ S, Klov x y := by
      intro x
      have hx : ∀ y : Word n, Klov x y * u x * u y = u x * (u y * Klov x y) := fun y => by ring
      simp_rw [hx, ← Finset.mul_sum]
      congr 1; simp only [u, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [h1]
    have h2 : ∑ x : Word n, u x * ∑ y ∈ S, Klov x y = ∑ x ∈ S, ∑ y ∈ S, Klov x y := by
      simp only [u, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h2]
    have hdiag : ∀ x ∈ S, ∑ y ∈ S, Klov x y = 1 := by
      intro x hx
      rw [← Finset.sum_erase_add _ _ hx]
      have hzero : ∑ y ∈ S.erase x, Klov x y = 0 := by
        apply Finset.sum_eq_zero; intro y hy
        have hmem := Finset.mem_erase.mp hy
        exact hS x hx y hmem.2 hmem.1.symm
      rw [hzero, zero_add]; unfold Klov; simp_rw [Klov1_self]; simp
    rw [Finset.sum_congr rfl hdiag]; simp
  have hklov := klov_quad_le u
  simp_rw [hUq] at hklov; rw [hQ] at hklov
  have hUsum : ∑ a : Word n, ∑ y ∈ S, Klov y a = (1 + 2 * beta) ^ n * (S.card : ℝ) := by
    rw [Finset.sum_comm]; simp_rw [sum_Klov_eq]; simp [mul_comm]
  have hexp : ∑ a : Word n, (∑ y ∈ S, Klov y a - 1) ^ 2 =
      ∑ a : Word n, (∑ y ∈ S, Klov y a) ^ 2 - 2 * ∑ a : Word n, (∑ y ∈ S, Klov y a) + (7 : ℝ) ^ n := by
    have ht : ∀ a : Word n, (∑ y ∈ S, Klov y a - 1) ^ 2 =
        (∑ y ∈ S, Klov y a) ^ 2 - 2 * (∑ y ∈ S, Klov y a) + 1 := fun a => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
  rw [hexp, hUsum]; linarith

private def fiber {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n) : Finset (Word n) :=
  Finset.univ.filter (fun a : Word n => ∀ i ∈ F, a i = x₀ i)

private theorem fiber_coverage_variance {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n) (S : Finset (Word n))
    (hS_frozen : ∀ y ∈ S, ∀ i ∈ F, y i = x₀ i)
    (hS_indep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → Klov y z = 0) :
    ∑ a ∈ fiber F x₀, ((1 + 2 * beta) ^ n * ∑ y ∈ S, K tParam y a - 1) ^ 2 ≤
      (7 : ℝ) ^ (n - F.card) - (1 + 2 * beta) ^ (n - F.card) * (S.card : ℝ) := by
  simp_rw [Finset.mul_sum, scale_K_eq_Klov]
  let m := Fintype.card {i : Fin n // i ∉ F}
  have hm : m = n - F.card := by simp [m, Fintype.card_subtype_compl]
  let e : Fin m ≃ {i : Fin n // i ∉ F} := (Fintype.equivFin {i : Fin n // i ∉ F}).symm
  let proj : Word n → Word m := fun y j => y (e j).1
  let lift : Word m → Word n := fun v i => if h : i ∈ F then x₀ i else v (e.symm ⟨i, h⟩)
  have hproj_lift : ∀ v : Word m, proj (lift v) = v := by
    intro v; ext j; simp [proj, lift, (e j).2]
  have hlift_proj : ∀ y, (∀ i ∈ F, y i = x₀ i) → lift (proj y) = y := by
    intro y hy; ext i
    by_cases h : i ∈ F
    · simp [lift, h, hy i h]
    · simp [lift, proj, h]
  have hKlov_lift : ∀ v w : Word m, Klov (lift v) (lift w) = Klov v w := by
    intro v w; unfold Klov
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
      (p := fun i : Fin n => i ∈ F) (f := fun i => Klov1 ((lift v) i) ((lift w) i))]
    have hF1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ F), Klov1 ((lift v) i) ((lift w) i) = 1 := by
      apply Finset.prod_eq_one; intro i hi; have hmi := (Finset.mem_filter.mp hi).2
      simp [lift, hmi, Klov1_self]
    rw [hF1, one_mul]; symm
    refine Finset.prod_bij (fun (j : Fin m) _ => (e j).1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e j).2⟩
    · intro j1 _ j2 _ hjeq; exact e.injective (Subtype.ext hjeq)
    · intro i hi; have hni := (Finset.mem_filter.mp hi).2
      refine ⟨e.symm ⟨i, hni⟩, Finset.mem_univ _, ?_⟩; simp
    · intro j _; simp [lift, (e j).2]
  let S' : Finset (Word m) := S.image proj
  have hS'_card : S'.card = S.card := by
    apply Finset.card_image_of_injOn
    intro y hy z hz hpeq
    have := congr_arg lift hpeq
    rwa [hlift_proj y (hS_frozen y hy), hlift_proj z (hS_frozen z hz)] at this
  have hS'_indep : ∀ y' ∈ S', ∀ z' ∈ S', y' ≠ z' → Klov y' z' = 0 := by
    intro y' hy' z' hz' hne
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hz' with ⟨z, hz, rfl⟩
    have hyz : y ≠ z := fun h => hne (by rw [h])
    have h0 := hS_indep y hy z hz hyz
    rw [← hlift_proj y (hS_frozen y hy), ← hlift_proj z (hS_frozen z hz)] at h0
    rwa [hKlov_lift] at h0
  have hsum_fiber :
      ∑ a ∈ fiber F x₀, (∑ y ∈ S, Klov y a - 1) ^ 2 =
      ∑ v : Word m, (∑ y' ∈ S', Klov y' v - 1) ^ 2 := by
    symm
    refine Finset.sum_bij (fun v _ => lift v) ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [lift, hi]⟩
    · intro v1 _ v2 _ hv
      have := congr_arg proj hv; rwa [hproj_lift v1, hproj_lift v2] at this
    · intro a ha; refine ⟨proj a, Finset.mem_univ _, hlift_proj a (Finset.mem_filter.mp ha).2⟩
    · intro v _; congr 1
      have hinj : Set.InjOn proj (S : Set (Word n)) := by
        intro y hy z hz hpeq
        have := congr_arg lift hpeq
        rwa [hlift_proj y (hS_frozen y hy), hlift_proj z (hS_frozen z hz)] at this
      rw [Finset.sum_image hinj]; congr 1; apply Finset.sum_congr rfl; intro y hy
      rw [← hKlov_lift (proj y) v, hlift_proj y (hS_frozen y hy)]
  rw [hsum_fiber, ← hm, ← hS'_card]
  exact lovasz_coverage_variance S' hS'_indep

private def adj1 (x y : Fin 7) : Prop := y = x ∨ y = x + 1 ∨ y = x - 1

private instance : DecidableRel adj1 := fun x y => by unfold adj1; infer_instance

private theorem adj1_symm {x y : Fin 7} (h : adj1 x y) : adj1 y x := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (by simp))
  · exact Or.inr (Or.inl (by simp))

private theorem adj1_symm_iff (x y : Fin 7) : (x = y ∨ x = y + 1 ∨ x = y - 1) ↔ adj1 x y :=
  ⟨fun h => adj1_symm h, fun h => adj1_symm h⟩

private theorem Klov1_eq_zero_of_not_adj1 {x y : Fin 7} (h : ¬ adj1 x y) : Klov1 x y = 0 := by
  unfold adj1 at h; push Not at h; unfold Klov1; simp [h.1, h.2.1, h.2.2]

private theorem Klov_eq_zero_of_exists_not_adj1 {n : ℕ} {x y : Word n}
    (h : ∃ i : Fin n, ¬ adj1 (x i) (y i)) : Klov x y = 0 := by
  rcases h with ⟨i, hi⟩; unfold Klov
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Klov1_eq_zero_of_not_adj1 hi)

private theorem cycle7_not_adj_iff_not_adj1 (x y : Fin 7) :
    (x ≠ y ∧ ¬ (cycleGraph 7).Adj x y) ↔ ¬ adj1 x y := by
  revert x y; decide

private theorem indep_implies_Klov_zero {n : ℕ} (S : Finset (Word n))
    (hS : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _)) :
    ∀ y ∈ S, ∀ z ∈ S, y ≠ z → Klov y z = 0 := by
  intro y hy z hz hyz
  have hna : ¬ (strongPow (cycleGraph 7) n).Adj y z := hS hy hz hyz
  have hex : ∃ i : Fin n, y i ≠ z i ∧ ¬ (cycleGraph 7).Adj (y i) (z i) := by
    by_contra hall; push Not at hall
    apply hna; refine ⟨hyz, fun i => ?_⟩
    exact or_iff_not_imp_left.mpr (hall i)
  rcases hex with ⟨i, hi⟩
  exact Klov_eq_zero_of_exists_not_adj1 ⟨i, (cycle7_not_adj_iff_not_adj1 (y i) (z i)).mp hi⟩

private def mu1 (x z : Fin 7) : ℝ :=
  if z = x then 2 * beta - 1 else if z = x + 1 ∨ z = x - 1 then 1 - beta else 0

private theorem mu1_nonneg (x z : Fin 7) : 0 ≤ mu1 x z := by
  have ⟨hb1, hb2⟩ := beta_half_lt_one; unfold mu1; split_ifs <;> linarith

private theorem mu1_symm (x z : Fin 7) : mu1 x z = mu1 z x := by
  unfold mu1
  have h0 : (z = x ↔ x = z) := eq_comm
  have h1 : (z = x + 1 ∨ z = x - 1 ↔ x = z + 1 ∨ x = z - 1) := by revert x z; decide
  simp only [h0, h1]

private theorem sum_shift_fin7 (x : Fin 7) (f : Fin 7 → ℝ) :
    ∑ z : Fin 7, f z = ∑ d : Fin 7, f (x + d) :=
  (Equiv.sum_comp (Equiv.addLeft x) f).symm

private theorem fin7_eq_add_iff :
    ∀ x d : Fin 7, (x + d = x ↔ d = 0) ∧ (x + d = x + 1 ↔ d = 1) ∧ (x + d = x - 1 ↔ d = 6) := by decide
private theorem fin7_adj1_add0 :
    ∀ x d : Fin 7, adj1 x (x + d) ↔ (d = 0 ∨ d = 1 ∨ d = 6) := by decide
private theorem fin7_adj1_add1 :
    ∀ x d : Fin 7, adj1 (x + 1) (x + d) ↔ (d = 0 ∨ d = 1 ∨ d = 2) := by decide
private theorem fin7_adj1_sub1 :
    ∀ x d : Fin 7, adj1 (x - 1) (x + d) ↔ (d = 0 ∨ d = 5 ∨ d = 6) := by decide

private theorem sum_mu1_eq_one (x : Fin 7) : ∑ z : Fin 7, mu1 x z = 1 := by
  rw [sum_shift_fin7 x, Fin.sum_univ_seven]
  unfold mu1; simp only [fin7_eq_add_iff]
  simp only [Fin.reduceEq, ↓reduceIte, or_self, or_true, or_false]
  ring

private theorem sum_mu1_adj1_eq_Klov1 (x u : Fin 7) (h : adj1 x u) :
    ∑ z : Fin 7, (if adj1 u z then mu1 x z else 0) = Klov1 u x := by
  rw [sum_shift_fin7 x, Fin.sum_univ_seven]
  have hc := fin7_eq_add_iff x
  rcases h with rfl | rfl | rfl
  · have hm := fin7_adj1_add0 u; simp_rw [hm]; simp [mu1, hc, Klov1_self]; ring
  · have hm := fin7_adj1_add1 x; simp_rw [hm]; simp [mu1, hc, Klov1_shift_add_one]; ring
  · have hm := fin7_adj1_sub1 x; simp_rw [hm]; simp [mu1, hc, Klov1_shift_sub_one]; ring

private def muFiber {n : ℕ} (F : Finset (Fin n)) (a z : Word n) : ℝ :=
  ∏ i : Fin n, if i ∈ F then (if z i = a i then 1 else 0) else mu1 (a i) (z i)

private theorem muFiber_nonneg {n : ℕ} (F : Finset (Fin n)) (a z : Word n) : 0 ≤ muFiber F a z := by
  apply Finset.prod_nonneg; intro i _; split_ifs <;> first | exact zero_le_one | exact le_rfl | exact mu1_nonneg _ _

private theorem muFiber_symm {n : ℕ} (F : Finset (Fin n)) (a z : Word n) :
    muFiber F a z = muFiber F z a := by
  unfold muFiber; apply Finset.prod_congr rfl; intro i _
  by_cases hi : i ∈ F <;> simp [hi, eq_comm, mu1_symm]

private theorem sum_muFiber_eq_one {n : ℕ} (F : Finset (Fin n)) (a : Word n) :
    ∑ z : Word n, muFiber F a z = 1 := by
  unfold muFiber
  rw [← Fintype.prod_sum (fun i (w : Fin 7) => if i ∈ F then (if w = a i then (1 : ℝ) else 0) else mu1 (a i) w)]
  apply Finset.prod_eq_one; intro i _
  by_cases hi : i ∈ F <;> simp [hi, sum_mu1_eq_one]

private theorem muFiber_eq_zero_of_not_frozen {n : ℕ} (F : Finset (Fin n)) {x₀ a z : Word n}
    (ha : a ∈ fiber F x₀) (hz : z ∉ fiber F x₀) : muFiber F a z = 0 := by
  have haF := (Finset.mem_filter.mp ha).2
  have hzF : ¬ ∀ i ∈ F, z i = x₀ i := fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  push Not at hzF; rcases hzF with ⟨i0, hi0F, hne⟩
  unfold muFiber; refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
  have hne' : z i0 ≠ a i0 := by rw [haF i0 hi0F]; exact hne
  simp [hi0F, hne']

private theorem sum_muFiber_fiber_eq_one {n : ℕ} (F : Finset (Fin n)) {x₀ a : Word n}
    (ha : a ∈ fiber F x₀) : ∑ z ∈ fiber F x₀, muFiber F a z = 1 := by
  rw [← sum_muFiber_eq_one F a]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro z _ hz; exact muFiber_eq_zero_of_not_frozen F ha hz

private theorem muFiber_eq_K_div {n : ℕ} (F : Finset (Fin n)) (a z : Word n) :
    muFiber F a z = if ∀ i ∈ F, z i = a i then K (1 - beta) a z / (2 * beta - 1) ^ F.card else 0 := by
  have hK1 : ∀ x y : Fin 7,
      ((if y = x then 1 - 2 * (1 - beta) else 0) +
        (if y = x + 1 then 1 - beta else 0) + (if y = x - 1 then 1 - beta else 0)) = mu1 x y := by
    intro x y
    have hne : x ≠ x + 1 ∧ x ≠ x - 1 ∧ x + 1 ≠ x - 1 := by revert x; decide
    rcases eq_or_ne y x with rfl | h0
    · simp [hne.1, hne.2.1, mu1]; ring
    · rcases eq_or_ne y (x + 1) with rfl | h1
      · simp [h0, hne.2.2, mu1]
      · rcases eq_or_ne y (x - 1) with rfl | h2
        · simp [h0, h1, mu1]
        · simp [h0, h1, h2, mu1]
  by_cases hz : ∀ i ∈ F, z i = a i
  · rw [if_pos hz]
    have h2b : (2 * beta - 1 : ℝ) ≠ 0 := by linarith [beta_half_lt_one.1]
    have hKeq : K (1 - beta) a z = ∏ i : Fin n, mu1 (a i) (z i) := by
      unfold K; exact Finset.prod_congr rfl (fun i _ => hK1 (a i) (z i))
    rw [hKeq, eq_div_iff (pow_ne_zero F.card h2b)]; unfold muFiber
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ F)]
    conv_rhs => rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ F)]
    have hF1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ F),
        (if i ∈ F then (if z i = a i then (1 : ℝ) else 0) else mu1 (a i) (z i)) = 1 := by
      apply Finset.prod_eq_one; intro i hi; have hmi := (Finset.mem_filter.mp hi).2; simp [hmi, hz i hmi]
    have hF2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ F), mu1 (a i) (z i) =
        (2 * beta - 1) ^ F.card := by
      have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ F), mu1 (a i) (z i) = 2 * beta - 1 := by
        intro i hi; have hmi := (Finset.mem_filter.mp hi).2; simp [mu1, hz i hmi]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hnotF : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F),
        (if i ∈ F then (if z i = a i then (1 : ℝ) else 0) else mu1 (a i) (z i)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F), mu1 (a i) (z i) := by
      apply Finset.prod_congr rfl; intro i hi; simp [(Finset.mem_filter.mp hi).2]
    rw [hF1, one_mul, hnotF, hF2, mul_comm]
  · rw [if_neg hz]; push Not at hz; rcases hz with ⟨i0, hi0, hne⟩
    unfold muFiber; refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_; simp [hi0, hne]

private theorem muFiber_box_coverage_eq_Klov {n : ℕ} (F : Finset (Fin n)) (a u : Word n)
    (hadj : ∀ i : Fin n, adj1 (a i) (u i)) (hF : ∀ i ∈ F, u i = a i) :
    ∑ z : Word n, (if ∀ i : Fin n, adj1 (u i) (z i) then muFiber F a z else 0) = Klov u a := by
  have hf : ∀ z : Word n, (if ∀ i : Fin n, adj1 (u i) (z i) then muFiber F a z else 0) =
      ∏ i : Fin n, ((if adj1 (u i) (z i) then (1 : ℝ) else 0) *
        (if i ∈ F then (if z i = a i then 1 else 0) else mu1 (a i) (z i))) := by
    intro z; by_cases hz : ∀ i : Fin n, adj1 (u i) (z i)
    · rw [if_pos hz]; unfold muFiber; apply Finset.prod_congr rfl; intro i _; simp [hz i]
    · rw [if_neg hz]; push Not at hz; rcases hz with ⟨i0, hi0⟩
      have hnot : ¬ (z i0 = u i0 ∨ z i0 = u i0 + 1 ∨ z i0 = u i0 - 1) := hi0
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp only [adj1, hnot, ↓reduceIte, zero_mul])
  simp_rw [hf]
  rw [← Fintype.prod_sum (fun i (w : Fin 7) =>
    (if adj1 (u i) w then (1 : ℝ) else 0) *
      (if i ∈ F then (if w = a i then 1 else 0) else mu1 (a i) w))]
  unfold Klov; apply Finset.prod_congr rfl; intro i _
  by_cases hi : i ∈ F
  · simp only [hi, ↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (a i)]
    · have hu := hF i hi; simp [hu, Klov1_self, adj1]
    · intro w _ hw; simp [hw]
    · intro hw; exact absurd (Finset.mem_univ (a i)) hw
  · simp only [hi, ↓reduceIte, ite_mul, one_mul, zero_mul]; exact sum_mu1_adj1_eq_Klov1 (a i) (u i) (hadj i)

private def boxCount {n : ℕ} (M : Finset (Word n)) (z : Word n) : ℕ :=
  (M.filter (fun u => ∀ i, adj1 (u i) (z i))).card
private def overlapMass {n : ℕ} (F : Finset (Fin n)) (a : Word n) (M : Finset (Word n)) : ℝ :=
  ∑ z : Word n, muFiber F a z * ((boxCount M z - 1 : ℕ) : ℝ)
private def holeMass {n : ℕ} (F : Finset (Fin n)) (a : Word n) (M : Finset (Word n)) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z => boxCount M z = 0), muFiber F a z
private def pairFactMass {n : ℕ} (F : Finset (Fin n)) (a : Word n) (M : Finset (Word n)) : ℝ :=
  ∑ z : Word n, muFiber F a z * ((boxCount M z).choose 2 : ℝ)

private theorem lovasz_eq_expected_boxCount {n : ℕ} (F : Finset (Fin n)) (a : Word n)
    (M : Finset (Word n)) (hMF : ∀ u ∈ M, ∀ i ∈ F, u i = a i) (hMin : ∀ u ∈ M, ∀ i : Fin n, adj1 (a i) (u i)) :
    (1 + 2 * beta) ^ n * ∑ u ∈ M, K tParam u a = ∑ z : Word n, muFiber F a z * (boxCount M z : ℝ) := by
  simp_rw [Finset.mul_sum, scale_K_eq_Klov]
  have hM : ∑ u ∈ M, Klov u a =
      ∑ u ∈ M, ∑ z : Word n, (if ∀ i, adj1 (u i) (z i) then muFiber F a z else 0) := by
    apply Finset.sum_congr rfl; intro u hu; exact (muFiber_box_coverage_eq_Klov F a u (hMin u hu) (hMF u hu)).symm
  rw [hM, Finset.sum_comm]; apply Finset.sum_congr rfl; intro z _
  have hc : (boxCount M z : ℝ) = ∑ u ∈ M, (if ∀ i, adj1 (u i) (z i) then (1 : ℝ) else 0) := by
    unfold boxCount; rw [Finset.card_filter]; push_cast; rfl
  rw [hc, Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring

private theorem nat_split_real (c : ℕ) :
    (c : ℝ) - 1 = ((c - 1 : ℕ) : ℝ) - (if c = 0 then (1 : ℝ) else 0) := by
  cases c with | zero => simp | succ k => simp

private theorem nat_pred_le_choose_two (c : ℕ) : c - 1 ≤ c.choose 2 := by
  rcases c with _ | _ | k
  · decide
  · decide
  · rw [Nat.choose_two_right]; refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
    simp only [Nat.add_sub_cancel]; nlinarith

private theorem exact_hole_overlap_split {n : ℕ} (F : Finset (Fin n)) (a : Word n)
    (M : Finset (Word n)) (hMF : ∀ u ∈ M, ∀ i ∈ F, u i = a i) (hMin : ∀ u ∈ M, ∀ i : Fin n, adj1 (a i) (u i)) :
    (1 + 2 * beta) ^ n * ∑ u ∈ M, K tParam u a - 1 = overlapMass F a M - holeMass F a M := by
  rw [lovasz_eq_expected_boxCount F a M hMF hMin]
  have hsub : ∑ z : Word n, muFiber F a z * (boxCount M z : ℝ) - 1 =
      ∑ z : Word n, muFiber F a z * ((boxCount M z : ℝ) - 1) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_muFiber_eq_one]
  rw [hsub]
  calc
    ∑ z : Word n, muFiber F a z * ((boxCount M z : ℝ) - 1)
      = ∑ z : Word n, (muFiber F a z * ((boxCount M z - 1 : ℕ) : ℝ) -
          if boxCount M z = 0 then muFiber F a z else 0) := by
          apply Finset.sum_congr rfl; intro z _; rw [nat_split_real (boxCount M z)]; split_ifs <;> ring
    _ = overlapMass F a M - holeMass F a M := by
          rw [Finset.sum_sub_distrib]; unfold overlapMass holeMass; rw [Finset.sum_filter]

private theorem overlapMass_le_pairFactMass {n : ℕ} (F : Finset (Fin n)) (a : Word n) (M : Finset (Word n)) :
    overlapMass F a M ≤ pairFactMass F a M := by
  apply Finset.sum_le_sum; intro z _
  refine mul_le_mul_of_nonneg_left ?_ (muFiber_nonneg F a z)
  exact_mod_cast nat_pred_le_choose_two (boxCount M z)

private theorem two_mul_choose_two (c : ℕ) : 2 * c.choose 2 = c * (c - 1) := by
  rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self c).two_dvd

private theorem two_mul_pairFactMass_eq_pairCov {n : ℕ} (F : Finset (Fin n)) (a : Word n) (M : Finset (Word n)) :
    2 * pairFactMass F a M =
      ∑ u ∈ M, ∑ v ∈ M.erase u, ∑ z : Word n,
        if (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) then muFiber F a z else 0 := by
  unfold pairFactMass; rw [Finset.mul_sum]
  have hterm : ∀ z : Word n,
      2 * (muFiber F a z * ((boxCount M z).choose 2 : ℝ)) =
      muFiber F a z * ∑ u ∈ M, ∑ v ∈ M.erase u,
        if (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) then (1 : ℝ) else 0 := by
    intro z
    have hc : ((2 * (boxCount M z).choose 2 : ℕ) : ℝ) =
        ∑ u ∈ M, ∑ v ∈ M.erase u,
          if (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) then (1 : ℝ) else 0 := by
      rw [two_mul_choose_two]
      let Az := M.filter (fun u => ∀ i, adj1 (u i) (z i))
      have hAz : boxCount M z = Az.card := rfl
      have h1_nat : Az.card * (Az.card - 1) = ∑ u ∈ Az, ∑ _v ∈ Az.erase u, 1 := by
        symm; calc
          ∑ u ∈ Az, ∑ _v ∈ Az.erase u, 1 = ∑ u ∈ Az, (Az.erase u).card := by simp
          _ = ∑ _u ∈ Az, (Az.card - 1) := Finset.sum_congr rfl (fun u hu => Finset.card_erase_of_mem hu)
          _ = Az.card * (Az.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
      have h1 : ((Az.card * (Az.card - 1) : ℕ) : ℝ) = ∑ u ∈ Az, ∑ v ∈ Az.erase u, (1 : ℝ) := by
        rw [h1_nat]; push_cast; rfl
      rw [hAz, h1]
      have h2 : ∑ u ∈ Az, ∑ v ∈ Az.erase u, (1 : ℝ) =
          ∑ u ∈ M, if ∀ i, adj1 (u i) (z i) then ∑ v ∈ Az.erase u, (1 : ℝ) else 0 := by
        unfold Az; rw [Finset.sum_filter]
      rw [h2]; apply Finset.sum_congr rfl; intro u _
      have h3 : ∑ v ∈ Az.erase u, (1 : ℝ) =
          ∑ v ∈ M.erase u, if ∀ i, adj1 (v i) (z i) then (1 : ℝ) else 0 := by
        have hset : Az.erase u = (M.erase u).filter (fun v => ∀ i, adj1 (v i) (z i)) := by
          ext v; simp only [Az, Finset.mem_erase, Finset.mem_filter]; tauto
        rw [hset, Finset.sum_filter]
      by_cases hu : ∀ i, adj1 (u i) (z i)
      · rw [if_pos hu, h3]; apply Finset.sum_congr rfl; intro v _; simp [hu]
      · rw [if_neg hu]; symm; apply Finset.sum_eq_zero; intro v _; simp [hu]
    calc
      2 * (muFiber F a z * ((boxCount M z).choose 2 : ℝ))
        = muFiber F a z * ((2 * (boxCount M z).choose 2 : ℕ) : ℝ) := by push_cast; ring
      _ = _ := by rw [hc]
  simp_rw [hterm]
  have hcomm : ∀ z : Word n,
      (muFiber F a z * ∑ u ∈ M, ∑ v ∈ M.erase u,
        if (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) then (1 : ℝ) else 0) =
      ∑ u ∈ M, ∑ v ∈ M.erase u,
        if (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) then muFiber F a z else 0 := by
    intro z; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
  simp_rw [hcomm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm

private def Phi1 (d : Fin 7) : ℝ :=
  if d = 0 then 1 + 2 * beta else if d = 1 ∨ d = 6 then 2 * beta else if d = 2 ∨ d = 5 then 2 * beta - 1 else 0

private theorem mu1_eq_decomp (x z : Fin 7) :
    mu1 x z = (if z = x then (1 : ℝ) else 0) * (2 * beta - 1) +
      (if z = x + 1 ∨ z = x - 1 then (1 : ℝ) else 0) * (1 - beta) := by
  have hne : x ≠ x + 1 ∧ x ≠ x - 1 := by revert x; decide
  unfold mu1
  rcases eq_or_ne z x with rfl | h0
  · simp [hne.1, hne.2]
  · rcases eq_or_ne z (x + 1) with rfl | h1
    · simp [h0]
    · rcases eq_or_ne z (x - 1) with rfl | h2
      · simp [h0]
      · simp [h0, h1, h2]

private theorem fin7_cases (d : Fin 7) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by revert d; decide
private theorem Phi1_0 : Phi1 0 = 1 + 2 * beta := by simp [Phi1]
private theorem Phi1_1 : Phi1 1 = 2 * beta := by simp [Phi1]
private theorem Phi1_2 : Phi1 2 = 2 * beta - 1 := by simp [Phi1]
private theorem Phi1_3 : Phi1 3 = 0 := by simp [Phi1]
private theorem Phi1_4 : Phi1 4 = 0 := by simp [Phi1]
private theorem Phi1_5 : Phi1 5 = 2 * beta - 1 := by simp [Phi1]
private theorem Phi1_6 : Phi1 6 = 2 * beta := by simp [Phi1]

private theorem sum_pairCov1_at_zero (d : Fin 7) :
    ∑ a : Fin 7, ∑ z : Fin 7,
      (if adj1 a 0 ∧ adj1 (d + a) 0 ∧ adj1 0 z ∧ adj1 0 (d + z) then mu1 a z else 0) = Phi1 d := by
  have hsplit : ∀ d' : Fin 7,
      (∑ a : Fin 7, ∑ z : Fin 7,
        (if adj1 a 0 ∧ adj1 (d' + a) 0 ∧ adj1 0 z ∧ adj1 0 (d' + z) then mu1 a z else 0)) =
      ((((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
          adj1 p.1 0 ∧ adj1 (d' + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 (d' + p.2) ∧ p.2 = p.1)).card : ℕ) : ℝ) * (2 * beta - 1) +
      ((((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
          adj1 p.1 0 ∧ adj1 (d' + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 (d' + p.2) ∧
            (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card : ℕ) : ℝ) * (1 - beta) := by
    intro d'
    have hpt : ∀ a z : Fin 7,
        (if adj1 a 0 ∧ adj1 (d' + a) 0 ∧ adj1 0 z ∧ adj1 0 (d' + z) then mu1 a z else 0) =
        (if adj1 a 0 ∧ adj1 (d' + a) 0 ∧ adj1 0 z ∧ adj1 0 (d' + z) ∧ z = a then (1 : ℝ) else 0) * (2 * beta - 1) +
        (if adj1 a 0 ∧ adj1 (d' + a) 0 ∧ adj1 0 z ∧ adj1 0 (d' + z) ∧ (z = a + 1 ∨ z = a - 1) then (1 : ℝ) else 0) * (1 - beta) := by
      intro a z
      have hne_a : a ≠ a + 1 ∧ a ≠ a - 1 := by revert a; decide
      by_cases hcond : adj1 a 0 ∧ adj1 (d' + a) 0 ∧ adj1 0 z ∧ adj1 0 (d' + z)
      · rw [if_pos hcond, mu1_eq_decomp]
        rcases eq_or_ne z a with rfl | hza
        · simp [hne_a.1, hne_a.2, hcond]
        · rcases eq_or_ne z (a + 1) with rfl | hza1
          · simp [hne_a.1.symm, hcond]
          · rcases eq_or_ne z (a - 1) with rfl | hza6
            · simp [hne_a.2.symm, hcond]
            · simp [hza, hza1, hza6]
      · rw [if_neg hcond, if_neg (fun x => hcond ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩),
          if_neg (fun x => hcond ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩)]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_product']
    congr 1 <;> rw [← Finset.sum_mul, Finset.sum_boole]
  rw [hsplit d]
  rcases fin7_cases d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((0 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((0 : Fin 7) + p.2) ∧ p.2 = p.1)).card = 3 := by decide
    have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((0 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((0 : Fin 7) + p.2) ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 4 := by decide
    rw [hc0, hc1, Phi1_0]; norm_num; ring
  · have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((1 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((1 : Fin 7) + p.2) ∧ p.2 = p.1)).card = 2 := by decide
    have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((1 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((1 : Fin 7) + p.2) ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 2 := by decide
    rw [hc0, hc1, Phi1_1]; norm_num; ring
  · have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((2 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((2 : Fin 7) + p.2) ∧ p.2 = p.1)).card = 1 := by decide
    have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((2 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((2 : Fin 7) + p.2) ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 0 := by decide
    rw [hc0, hc1, Phi1_2]; norm_num
  · have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((3 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((3 : Fin 7) + p.2) ∧ p.2 = p.1)).card = 0 := by decide
    have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((3 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((3 : Fin 7) + p.2) ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 0 := by decide
    rw [hc0, hc1, Phi1_3]; norm_num
  · have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((4 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((4 : Fin 7) + p.2) ∧ p.2 = p.1)).card = 0 := by decide
    have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((4 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((4 : Fin 7) + p.2) ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 0 := by decide
    rw [hc0, hc1, Phi1_4]; norm_num
  · have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((5 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((5 : Fin 7) + p.2) ∧ p.2 = p.1)).card = 1 := by decide
    have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((5 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((5 : Fin 7) + p.2) ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 0 := by decide
    rw [hc0, hc1, Phi1_5]; norm_num
  · have hc0 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((6 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((6 : Fin 7) + p.2) ∧ p.2 = p.1)).card = 2 := by decide
    have hc1 : ((Finset.univ (α := Fin 7) ×ˢ Finset.univ (α := Fin 7)).filter (fun p =>
        adj1 p.1 0 ∧ adj1 ((6 : Fin 7) + p.1) 0 ∧ adj1 0 p.2 ∧ adj1 0 ((6 : Fin 7) + p.2) ∧ (p.2 = p.1 + 1 ∨ p.2 = p.1 - 1))).card = 2 := by decide
    rw [hc0, hc1, Phi1_6]; norm_num; ring

private theorem fin7_adj1_shift_l (u a : Fin 7) : adj1 (u + a) u ↔ adj1 a 0 := by revert u a; decide
private theorem fin7_adj1_shift_v (u v a : Fin 7) : adj1 (u + a) v ↔ adj1 (u - v + a) 0 := by revert u v a; decide
private theorem fin7_adj1_shift_r (u z : Fin 7) : adj1 u (u + z) ↔ adj1 0 z := by revert u z; decide
private theorem fin7_adj1_shift_rv (u v z : Fin 7) : adj1 v (u + z) ↔ adj1 0 (u - v + z) := by revert u v z; decide
private theorem fin7_add_cancel_eq (u a z : Fin 7) : u + z = u + a ↔ z = a := by revert u a z; decide
private theorem fin7_add_adj_pair (u a z : Fin 7) :
    (u + z = u + a + 1 ∨ u + z = u + a - 1 ↔ z = a + 1 ∨ z = a - 1) := by revert u a z; decide

private theorem sum_pairCov1_eq_Phi1 (u v : Fin 7) :
    ∑ a : Fin 7, ∑ z : Fin 7,
      (if adj1 a u ∧ adj1 a v ∧ adj1 u z ∧ adj1 v z then mu1 a z else 0) = Phi1 (u - v) := by
  have hshift_a : ∀ f : Fin 7 → ℝ, ∑ a : Fin 7, f a = ∑ a : Fin 7, f (u + a) :=
    fun f => (Equiv.sum_comp (Equiv.addLeft u) f).symm
  rw [hshift_a]
  have hshift_z : ∀ a : Fin 7,
      (∑ z : Fin 7, if adj1 (u + a) u ∧ adj1 (u + a) v ∧ adj1 u z ∧ adj1 v z then mu1 (u + a) z else 0) =
      ∑ z : Fin 7, if adj1 (u + a) u ∧ adj1 (u + a) v ∧ adj1 u (u + z) ∧ adj1 v (u + z) then mu1 (u + a) (u + z) else 0 :=
    fun a => (Equiv.sum_comp (Equiv.addLeft u) _).symm
  simp_rw [hshift_z]
  have htrans : ∀ a z : Fin 7,
      (adj1 (u + a) u ↔ adj1 a 0) ∧ (adj1 (u + a) v ↔ adj1 (u - v + a) 0) ∧
      (adj1 u (u + z) ↔ adj1 0 z) ∧ (adj1 v (u + z) ↔ adj1 0 (u - v + z)) ∧ (mu1 (u + a) (u + z) = mu1 a z) := by
    intro a z
    refine ⟨fin7_adj1_shift_l u a, fin7_adj1_shift_v u v a, fin7_adj1_shift_r u z, fin7_adj1_shift_rv u v z, ?_⟩
    unfold mu1; simp only [fin7_add_cancel_eq u a z, fin7_add_adj_pair u a z]
  have hrewrite :
      ∑ a : Fin 7, ∑ z : Fin 7,
        (if adj1 (u + a) u ∧ adj1 (u + a) v ∧ adj1 u (u + z) ∧ adj1 v (u + z) then mu1 (u + a) (u + z) else 0) =
      ∑ a : Fin 7, ∑ z : Fin 7,
        (if adj1 a 0 ∧ adj1 (u - v + a) 0 ∧ adj1 0 z ∧ adj1 0 (u - v + z) then mu1 a z else 0) := by
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro z _
    have ht := htrans a z; simp only [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2]
  rw [hrewrite]; exact sum_pairCov1_at_zero (u - v)

private theorem sum_fiber_pairFactMass_eq_Phi {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n)
    (S : Finset (Word n)) (hS_frozen : ∀ y ∈ S, ∀ i ∈ F, y i = x₀ i) :
    2 * ∑ a ∈ fiber F x₀, pairFactMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) =
      ∑ u ∈ S, ∑ v ∈ S.erase u, ∏ i : Fin n, (if i ∈ F then 1 else Phi1 (u i - v i)) := by
  have hstep : ∀ a ∈ fiber F x₀,
      2 * pairFactMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) =
      ∑ u ∈ S, ∑ v ∈ S.erase u, ∑ z : Word n,
        if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧
            (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i))
          then muFiber F a z else 0 := by
    intro a _
    rw [two_mul_pairFactMass_eq_pairCov]
    let Ma := S.filter (fun u => ∀ i, adj1 (a i) (u i))
    have h1 : (∑ u ∈ Ma, ∑ v ∈ Ma.erase u, ∑ z : Word n,
        if (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) then muFiber F a z else 0) =
        ∑ u ∈ S, if ∀ i, adj1 (a i) (u i) then
          ∑ v ∈ Ma.erase u, ∑ z : Word n,
            if (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) then muFiber F a z else 0
        else 0 := by
      unfold Ma; rw [Finset.sum_filter]
    rw [h1]; apply Finset.sum_congr rfl; intro u _
    have h2 : (∑ v ∈ Ma.erase u, ∑ z : Word n,
        if (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) then muFiber F a z else 0) =
        ∑ v ∈ S.erase u, if ∀ i, adj1 (a i) (v i) then
          ∑ z : Word n, if (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i)) then muFiber F a z else 0
        else 0 := by
      have hsub : Ma.erase u = (S.erase u).filter (fun v => ∀ i, adj1 (a i) (v i)) := by
        ext v; simp only [Ma, Finset.mem_erase, Finset.mem_filter]; tauto
      rw [hsub, Finset.sum_filter]
    by_cases hu : ∀ i, adj1 (a i) (u i)
    · rw [if_pos hu, h2]; apply Finset.sum_congr rfl; intro v _
      by_cases hv : ∀ i, adj1 (a i) (v i)
      · rw [if_pos hv]; apply Finset.sum_congr rfl; intro z _; simp [hu, hv]
      · rw [if_neg hv]; symm; apply Finset.sum_eq_zero; intro z _; simp [hv]
    · rw [if_neg hu]; symm; apply Finset.sum_eq_zero; intro v _; apply Finset.sum_eq_zero; intro z _; simp [hu]
  rw [Finset.mul_sum, Finset.sum_congr rfl hstep]
  have hswap1 :
      (∑ a ∈ fiber F x₀, ∑ u ∈ S, ∑ v ∈ S.erase u, ∑ z : Word n,
        if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧ (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i))
          then muFiber F a z else 0) =
      ∑ u ∈ S, ∑ v ∈ S.erase u, ∑ a ∈ fiber F x₀, ∑ z : Word n,
        if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧ (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i))
          then muFiber F a z else 0 := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_comm]
  rw [hswap1]
  have hpair_eq : ∀ u ∈ S, ∀ v ∈ S,
      (∑ a ∈ fiber F x₀, ∑ z : Word n,
        if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧ (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i))
          then muFiber F a z else 0) =
      ∏ i : Fin n, (if i ∈ F then 1 else Phi1 (u i - v i)) := by
    intro u hu v hv
    have huF := hS_frozen u hu; have hvF := hS_frozen v hv
    let g : Fin n → Fin 7 → Fin 7 → ℝ := fun i a_i z_i =>
      if i ∈ F then (if a_i = x₀ i ∧ z_i = x₀ i then 1 else 0)
      else (if adj1 a_i (u i) ∧ adj1 a_i (v i) ∧ adj1 (u i) z_i ∧ adj1 (v i) z_i then mu1 a_i z_i else 0)
    have hprod_id : ∀ a z : Word n,
        (if a ∈ fiber F x₀ then
          (if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧ (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i))
            then muFiber F a z else 0) else 0) = ∏ i : Fin n, g i (a i) (z i) := by
      intro a z
      by_cases ha : a ∈ fiber F x₀
      · have haF := (Finset.mem_filter.mp ha).2; rw [if_pos ha]
        by_cases hc : (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧ (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i))
        · rw [if_pos hc]; unfold muFiber; apply Finset.prod_congr rfl; intro i _
          by_cases hi : i ∈ F
          · have hz_eq : z i = a i ↔ (a i = x₀ i ∧ z i = x₀ i) := by rw [haF i hi]; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
            simp [g, hi, hz_eq]
          · simp [g, hi, hc.1 i, hc.2.1 i, hc.2.2.1 i, hc.2.2.2 i]
        · rw [if_neg hc]; symm
          by_cases hz : ∀ i ∈ F, z i = x₀ i
          · have hc_not : ¬ (∀ i, adj1 (a i) (u i) ∧ adj1 (a i) (v i) ∧ adj1 (u i) (z i) ∧ adj1 (v i) (z i)) := by
              intro hall; apply hc; exact ⟨fun i => (hall i).1, fun i => (hall i).2.1, fun i => (hall i).2.2.1, fun i => (hall i).2.2.2⟩
            push Not at hc_not; rcases hc_not with ⟨i0, hi0⟩
            refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
            by_cases hi0F : i0 ∈ F
            · exfalso
              have ha_u : adj1 (a i0) (u i0) := by rw [haF i0 hi0F, huF i0 hi0F]; exact Or.inl rfl
              have ha_v : adj1 (a i0) (v i0) := by rw [haF i0 hi0F, hvF i0 hi0F]; exact Or.inl rfl
              have hu_z : adj1 (u i0) (z i0) := by rw [huF i0 hi0F, hz i0 hi0F]; exact Or.inl rfl
              have hv_z : adj1 (v i0) (z i0) := by rw [hvF i0 hi0F, hz i0 hi0F]; exact Or.inl rfl
              exact absurd hv_z (by simpa [adj1] using hi0 ha_u ha_v hu_z)
            · simp only [g, hi0F, ↓reduceIte]
              split_ifs with hcond
              · exact absurd hcond.2.2.2 (by simpa [adj1] using hi0 hcond.1 hcond.2.1 hcond.2.2.1)
              · rfl
          · push Not at hz; rcases hz with ⟨i0, hi0F, hne⟩
            refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_; simp [g, hi0F, hne]
      · rw [if_neg ha]
        have ha_not : ¬ ∀ i ∈ F, a i = x₀ i := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        push Not at ha_not; rcases ha_not with ⟨i0, hi0F, hne⟩
        symm; refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_; simp [g, hi0F, hne]
    have hsum_all :
        (∑ a ∈ fiber F x₀, ∑ z : Word n,
          (if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧ (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i))
            then muFiber F a z else 0)) =
        ∑ a : Word n, ∑ z : Word n, ∏ i : Fin n, g i (a i) (z i) := by
      have hf1 : (∑ a ∈ fiber F x₀, ∑ z : Word n,
          (if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧ (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i))
            then muFiber F a z else 0)) =
          ∑ a : Word n, if a ∈ fiber F x₀ then ∑ z : Word n,
            (if (∀ i, adj1 (a i) (u i)) ∧ (∀ i, adj1 (a i) (v i)) ∧ (∀ i, adj1 (u i) (z i)) ∧ (∀ i, adj1 (v i) (z i))
              then muFiber F a z else 0) else 0 := by
        rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext a; simp) (fun _ _ => rfl)
      rw [hf1]; apply Finset.sum_congr rfl; intro a _
      by_cases ha : a ∈ fiber F x₀
      · rw [if_pos ha]; apply Finset.sum_congr rfl; intro z _; simpa [ha] using hprod_id a z
      · rw [if_neg ha]; symm; apply Finset.sum_eq_zero; intro z _
        have hp := hprod_id a z; simp only [ha, ↓reduceIte] at hp; exact hp.symm
    rw [hsum_all]
    have hsplit_pair : ∀ (f : Fin n → Fin 7 → Fin 7 → ℝ),
        (∑ a : Word n, ∑ z : Word n, ∏ i : Fin n, f i (a i) (z i)) =
        ∏ i : Fin n, ∑ a_i : Fin 7, ∑ z_i : Fin 7, f i a_i z_i := by
      intro f
      have hf_prod : ∀ a : Word n, ∑ z : Word n, ∏ i : Fin n, f i (a i) (z i) =
          ∏ i : Fin n, ∑ z_i : Fin 7, f i (a i) z_i :=
        fun a => (Fintype.prod_sum (fun i z_i => f i (a i) z_i)).symm
      simp_rw [hf_prod]; exact (Fintype.prod_sum (fun i a_i => ∑ z_i : Fin 7, f i a_i z_i)).symm
    rw [hsplit_pair g]; apply Finset.prod_congr rfl; intro i _
    by_cases hi : i ∈ F
    · rw [if_pos hi]
      have hgi : ∀ a_i z_i : Fin 7, g i a_i z_i = if a_i = x₀ i ∧ z_i = x₀ i then (1 : ℝ) else 0 := by
        intro a_i z_i; simp [g, hi]
      simp_rw [hgi]
      rw [Finset.sum_eq_single (x₀ i)]
      · rw [Finset.sum_eq_single (x₀ i)] <;> simp
      · intro a_i _ ha; apply Finset.sum_eq_zero; intro z_i _; simp [ha]
      · intro hx; exact absurd (Finset.mem_univ (x₀ i)) hx
    · rw [if_neg hi]
      have hgi : ∀ a_i z_i : Fin 7, g i a_i z_i =
          (if adj1 a_i (u i) ∧ adj1 a_i (v i) ∧ adj1 (u i) z_i ∧ adj1 (v i) z_i then mu1 a_i z_i else 0) := by
        intro a_i z_i; simp [g, hi]
      simp_rw [hgi]; exact sum_pairCov1_eq_Phi1 (u i) (v i)
  apply Finset.sum_congr rfl; intro u hu
  apply Finset.sum_congr rfl; intro v hv
  exact hpair_eq u hu v (Finset.mem_erase.mp hv).2

private theorem card_fiber {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n) :
    ((fiber F x₀).card : ℝ) = (7 : ℝ) ^ (n - F.card) := by
  let m := Fintype.card {i : Fin n // i ∉ F}
  have hm : m = n - F.card := by simp [m, Fintype.card_subtype_compl]
  let e : Fin m ≃ {i : Fin n // i ∉ F} := (Fintype.equivFin {i : Fin n // i ∉ F}).symm
  let proj : Word n → Word m := fun y j => y (e j).1
  let lift : Word m → Word n := fun v i => if h : i ∈ F then x₀ i else v (e.symm ⟨i, h⟩)
  have hproj_lift : ∀ v : Word m, proj (lift v) = v := by
    intro v; ext j; simp [proj, lift, (e j).2]
  have hlift_proj : ∀ y, (∀ i ∈ F, y i = x₀ i) → lift (proj y) = y := by
    intro y hy; ext i
    by_cases h : i ∈ F
    · simp [lift, h, hy i h]
    · simp [lift, proj, h]
  have hcard : (fiber F x₀).card = (Finset.univ : Finset (Word m)).card := by
    symm
    refine Finset.card_bij (fun v _ => lift v) ?_ ?_ ?_
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [lift, hi]⟩
    · intro v1 _ v2 _ hv
      have := congr_arg proj hv; rwa [hproj_lift v1, hproj_lift v2] at this
    · intro a ha; exact ⟨proj a, Finset.mem_univ _, hlift_proj a (Finset.mem_filter.mp ha).2⟩
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hm]
  push_cast; rfl

private theorem sum_fiber_Klov {n : ℕ} (F : Finset (Fin n)) (x₀ u : Word n)
    (hu : ∀ i ∈ F, u i = x₀ i) :
    ∑ a ∈ fiber F x₀, Klov u a = (1 + 2 * beta) ^ (n - F.card) := by
  let g : Fin n → Fin 7 → ℝ := fun i a_i =>
    if i ∈ F then (if a_i = x₀ i then 1 else 0) else Klov1 (u i) a_i
  have hprod : ∀ a : Word n,
      (if a ∈ fiber F x₀ then Klov u a else 0) = ∏ i : Fin n, g i (a i) := by
    intro a
    by_cases ha : a ∈ fiber F x₀
    · have haF := (Finset.mem_filter.mp ha).2
      rw [if_pos ha]; unfold Klov; apply Finset.prod_congr rfl; intro i _
      by_cases hi : i ∈ F
      · simp [g, hi, haF i hi, hu i hi, Klov1_self]
      · simp [g, hi]
    · rw [if_neg ha]
      have ha_not : ¬ ∀ i ∈ F, a i = x₀ i := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      push Not at ha_not; rcases ha_not with ⟨i0, hi0F, hne⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [g, hi0F, hne])
  have hsum : ∑ a ∈ fiber F x₀, Klov u a = ∑ a : Word n, ∏ i : Fin n, g i (a i) := by
    have hf : Finset.univ.filter (fun a : Word n => a ∈ fiber F x₀) = fiber F x₀ := by ext a; simp
    rw [← hf, Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ => hprod a
  rw [hsum, ← Fintype.prod_sum (fun i a_i => g i a_i)]
  have hfac : ∀ i : Fin n, (∑ a_i : Fin 7, g i a_i) = if i ∈ F then 1 else 1 + 2 * beta := by
    intro i; by_cases hi : i ∈ F
    · simp only [g, hi, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [g, hi, ↓reduceIte, sum_Klov1_eq]
  simp_rw [hfac, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ F)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ F), (if i ∈ F then (1 : ℝ) else 1 + 2 * beta) = 1 := by
    apply Finset.prod_eq_one; intro i hi; simp [(Finset.mem_filter.mp hi).2]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F), (if i ∈ F then (1 : ℝ) else 1 + 2 * beta) =
      (1 + 2 * beta) ^ (n - F.card) := by
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ F),
        (if i ∈ F then (1 : ℝ) else 1 + 2 * beta) = 1 + 2 * beta := by
      intro i hi; simp [(Finset.mem_filter.mp hi).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    have hcompl : (Finset.univ.filter (fun i : Fin n => ¬ i ∈ F)).card = n - F.card := by
      have hc : Finset.univ.filter (fun i : Fin n => ¬ i ∈ F) = Fᶜ := by ext i; simp
      rw [hc, Finset.card_compl, Fintype.card_fin]
    rw [hcompl]
  rw [h1, one_mul, h2]

private theorem sum_Ma_K_eq_S_Klov {n : ℕ} (a : Word n) (S : Finset (Word n)) :
    (1 + 2 * beta) ^ n * ∑ u ∈ S.filter (fun u => ∀ i, adj1 (a i) (u i)), K tParam u a =
      ∑ u ∈ S, Klov u a := by
  rw [Finset.mul_sum]
  simp_rw [scale_K_eq_Klov]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro u _
  by_cases hu : ∀ i, adj1 (a i) (u i)
  · rw [if_pos hu]
  · rw [if_neg hu]; symm
    push Not at hu; rcases hu with ⟨i, hi⟩
    exact Klov_eq_zero_of_exists_not_adj1 ⟨i, fun h => hi (adj1_symm h)⟩

private theorem fiber_hole_overlap_conservation {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n)
    (S : Finset (Word n)) (hS_frozen : ∀ y ∈ S, ∀ i ∈ F, y i = x₀ i) :
    (1 + 2 * beta) ^ (n - F.card) * (S.card : ℝ) +
        ∑ a ∈ fiber F x₀, holeMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) =
      (7 : ℝ) ^ (n - F.card) +
        ∑ a ∈ fiber F x₀, overlapMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) := by
  have hdiff :
      ∑ a ∈ fiber F x₀,
        (overlapMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) -
          holeMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i)))) =
      (S.card : ℝ) * (1 + 2 * beta) ^ (n - F.card) - (7 : ℝ) ^ (n - F.card) := by
    have hpt : ∀ a ∈ fiber F x₀,
        overlapMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) -
          holeMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) =
        (∑ u ∈ S, Klov u a) - 1 := by
      intro a ha
      have haF := (Finset.mem_filter.mp ha).2
      have hsp := exact_hole_overlap_split F a (S.filter (fun u => ∀ i, adj1 (a i) (u i)))
        (fun u hu i hi => by
          have huS := (Finset.mem_filter.mp hu).1
          rw [hS_frozen u huS i hi, haF i hi])
        (fun u hu => (Finset.mem_filter.mp hu).2)
      rw [← hsp, sum_Ma_K_eq_S_Klov]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_fiber, Finset.sum_comm]
    have hS_sum : ∑ u ∈ S, ∑ a ∈ fiber F x₀, Klov u a = (S.card : ℝ) * (1 + 2 * beta) ^ (n - F.card) := by
      have hterm : ∀ u ∈ S, ∑ a ∈ fiber F x₀, Klov u a = (1 + 2 * beta) ^ (n - F.card) :=
        fun u hu => sum_fiber_Klov F x₀ u (hS_frozen u hu)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hS_sum]
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

private theorem uncovFiber_le_sum_holeMass {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n) (S : Finset (Word n)) :
    (((fiber F x₀).filter (fun z => ∀ u ∈ S, ¬ ∀ i, adj1 (u i) (z i))).card : ℝ) ≤
      ∑ a ∈ fiber F x₀, holeMass F a (S.filter (fun u => ∀ i, adj1 (a i) (u i))) := by
  let uncov := (fiber F x₀).filter (fun z => ∀ u ∈ S, ¬ ∀ i, adj1 (u i) (z i))
  have hlhs : (uncov.card : ℝ) = ∑ a ∈ fiber F x₀, ∑ z ∈ uncov, muFiber F a z := by
    rw [Finset.sum_comm]
    have h1 : (uncov.card : ℝ) = ∑ _z ∈ uncov, (1 : ℝ) := by simp
    rw [h1]; apply Finset.sum_congr rfl; intro z hz
    have hzf : z ∈ fiber F x₀ := (Finset.mem_filter.mp hz).1
    symm
    calc
      ∑ a ∈ fiber F x₀, muFiber F a z
        = ∑ a ∈ fiber F x₀, muFiber F z a := Finset.sum_congr rfl (fun a _ => muFiber_symm F a z)
      _ = 1 := sum_muFiber_fiber_eq_one F hzf
  rw [hlhs]
  apply Finset.sum_le_sum; intro a _
  unfold holeMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    have hz_nc := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold boxCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu
    exact hz_nc u (Finset.mem_filter.mp hu).1
  · intro z _ _; exact muFiber_nonneg F a z

private theorem H1_proved :
    OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  dsimp only [OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1]
  intro n F x₀ S hInd hFrozen
  have hS_frozen : ∀ y ∈ S, ∀ i ∈ F, y i = x₀ i := fun y hy i hi => (hFrozen y hy i hi).symm
  have hq_iff : ∀ a y : Word n,
      (∀ i, a i = y i ∨ a i = y i + 1 ∨ a i = y i - 1) ↔ (∀ i, adj1 (a i) (y i)) := by
    intro a y; exact forall_congr' (fun i => adj1_symm_iff (a i) (y i))
  let Ma0 : Word n → Finset (Word n) := fun a => S.filter (fun u => ∀ i, adj1 (a i) (u i))
  have hC_eq : ∀ (a z : Word n) {inst : DecidablePred (fun u : Word n => (∀ i, a i = u i ∨ a i = u i + 1 ∨ a i = u i - 1) ∧ (∀ i, u i = z i ∨ u i = z i + 1 ∨ u i = z i - 1))},
      (@Finset.filter (Word n) _ inst S).card = boxCount (Ma0 a) z := by
    intro a z inst; unfold boxCount Ma0; congr 1; ext u
    simp only [Finset.mem_filter, hq_iff]
    tauto
  have hmu_eq : ∀ (a z : Word n) {inst : Decidable (∀ i ∈ F, z i = a i)},
      (@ite ℝ (∀ i ∈ F, z i = a i) inst (K2 (1 - beta) a z / (2 * beta - 1) ^ F.card) 0) =
        muFiber F a z := by
    intro a z inst; rw [muFiber_eq_K_div, K_eq_K2]
    by_cases h : ∀ i ∈ F, z i = a i <;> simp [h]
  have hO_eq : ∀ (a : Word n) {inst1 : ∀ z, Decidable (∀ i ∈ F, z i = a i)}
      {inst2 : ∀ z, DecidablePred (fun u : Word n => (∀ i, a i = u i ∨ a i = u i + 1 ∨ a i = u i - 1) ∧ (∀ i, u i = z i ∨ u i = z i + 1 ∨ u i = z i - 1))},
      (∑ z : Word n,
        (@ite ℝ (∀ i ∈ F, z i = a i) (inst1 z) (K2 (1 - beta) a z / (2 * beta - 1) ^ F.card) 0) *
          (((@Finset.filter (Word n) _ (inst2 z) S).card - 1 : ℕ) : ℝ)) =
        overlapMass F a (Ma0 a) := by
    intro a inst1 inst2; unfold overlapMass; apply Finset.sum_congr rfl; intro z _; rw [hmu_eq a z, hC_eq a z]
  have hU_eq : ∀ (a : Word n) {inst1 : ∀ z, Decidable (∀ i ∈ F, z i = a i)}
      {inst2 : ∀ z, DecidablePred (fun u : Word n => (∀ i, a i = u i ∨ a i = u i + 1 ∨ a i = u i - 1) ∧ (∀ i, u i = z i ∨ u i = z i + 1 ∨ u i = z i - 1))},
      (∑ z : Word n, if (@Finset.filter (Word n) _ (inst2 z) S).card = 0 then
          (@ite ℝ (∀ i ∈ F, z i = a i) (inst1 z) (K2 (1 - beta) a z / (2 * beta - 1) ^ F.card) 0) else 0) =
        holeMass F a (Ma0 a) := by
    intro a inst1 inst2; unfold holeMass; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun z _ => hmu_eq a z)
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hC_eq a z]
  have hP2_eq : ∀ (a : Word n) {inst1 : ∀ z, Decidable (∀ i ∈ F, z i = a i)}
      {inst2 : ∀ z, DecidablePred (fun u : Word n => (∀ i, a i = u i ∨ a i = u i + 1 ∨ a i = u i - 1) ∧ (∀ i, u i = z i ∨ u i = z i + 1 ∨ u i = z i - 1))},
      (∑ z : Word n,
        (@ite ℝ (∀ i ∈ F, z i = a i) (inst1 z) (K2 (1 - beta) a z / (2 * beta - 1) ^ F.card) 0) *
          (((@Finset.filter (Word n) _ (inst2 z) S).card).choose 2 : ℝ)) =
        pairFactMass F a (Ma0 a) := by
    intro a inst1 inst2; unfold pairFactMass; apply Finset.sum_congr rfl; intro z _; rw [hmu_eq a z, hC_eq a z]
  dsimp only [K2, beta, cosPi7] at hO_eq hU_eq hP2_eq
  have h1 : ∀ (M : Word n → Finset (Word n)) (a : Word n),
      (∀ i ∈ F, a i = x₀ i) → M a ⊆ S →
      (∀ y ∈ S, (∀ i, a i = y i ∨ a i = y i + 1 ∨ a i = y i - 1) → y ∈ M a) →
      overlapMass F a (Ma0 a) - holeMass F a (Ma0 a) =
        (1 + 2 * beta) ^ n * ∑ u ∈ M a, K2 tParam u a - 1 := by
    intro M a haF hMS hMsup
    have haF' : ∀ u ∈ Ma0 a, ∀ i ∈ F, u i = a i := by
      intro u hu i hi; rw [hS_frozen u (Finset.mem_filter.mp hu).1 i hi, haF i hi]
    rw [← exact_hole_overlap_split F a (Ma0 a) haF' (fun u hu => (Finset.mem_filter.mp hu).2)]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [← K_eq_K2, scale_K_eq_Klov]
    have hMa_sub : Ma0 a ⊆ M a := by
      intro u hu
      exact hMsup u (Finset.mem_filter.mp hu).1 ((hq_iff a u).mpr (Finset.mem_filter.mp hu).2)
    refine Finset.sum_subset hMa_sub ?_
    intro u huM huMa
    have huS := hMS huM
    have hna : ¬ ∀ i, adj1 (a i) (u i) := fun h => huMa (Finset.mem_filter.mpr ⟨huS, h⟩)
    push Not at hna; rcases hna with ⟨i, hi⟩
    exact Klov_eq_zero_of_exists_not_adj1 ⟨i, fun h => hi (adj1_symm h)⟩
  have h1' := h1; dsimp only [K2, tParam, beta, cosPi7] at h1'
  have hfold_fiber : ∀ {inst : DecidablePred (fun a : Word n => ∀ i ∈ F, a i = x₀ i)} (f : Word n → ℝ),
      (∑ a : Word n, @ite ℝ (∀ i ∈ F, a i = x₀ i) (inst a) (f a) 0) = ∑ a ∈ fiber F x₀, f a := by
    intro inst f
    have hf : @Finset.filter (Word n) (fun a => ∀ i ∈ F, a i = x₀ i) inst Finset.univ = fiber F x₀ := by
      ext a; simp [fiber]
    rw [← hf, @Finset.sum_filter (Word n) ℝ _ _ (fun a => ∀ i ∈ F, a i = x₀ i) inst]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M a haF hMS hMsup
    rw [hO_eq a, hU_eq a]; exact h1' M a haF hMS hMsup
  · intro a
    rw [hO_eq a, hP2_eq a]; exact overlapMass_le_pairFactMass F a (Ma0 a)
  · simp_rw [hO_eq, hU_eq, hfold_fiber]
    have hcv := fiber_coverage_variance F x₀ S hS_frozen (indep_implies_Klov_zero S hInd)
    have hpt : ∀ a ∈ fiber F x₀,
        (overlapMass F a (Ma0 a) - holeMass F a (Ma0 a)) ^ 2 =
          ((1 + 2 * beta) ^ n * ∑ y ∈ S, K tParam y a - 1) ^ 2 := by
      intro a ha
      have haF := (Finset.mem_filter.mp ha).2
      have hM := h1 Ma0 a haF (Finset.filter_subset _ _) (fun y hy hqy => Finset.mem_filter.mpr ⟨hy, (hq_iff a y).mp hqy⟩)
      rw [hM]; congr 2; rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [← K_eq_K2, scale_K_eq_Klov]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro y hyS hyMa
      have hna : ¬ ∀ i, adj1 (a i) (y i) := fun h => hyMa (Finset.mem_filter.mpr ⟨hyS, h⟩)
      push Not at hna; rcases hna with ⟨i, hi⟩
      exact Klov_eq_zero_of_exists_not_adj1 ⟨i, fun h => hi (adj1_symm h)⟩
    rw [Finset.sum_congr rfl hpt]
    dsimp only [beta, cosPi7] at hcv ⊢
    exact hcv
  · simp_rw [hU_eq, hO_eq, hfold_fiber]
    have hcons := fiber_hole_overlap_conservation F x₀ S hS_frozen
    dsimp only [beta, cosPi7] at hcons ⊢
    exact hcons
  · simp_rw [hU_eq, hfold_fiber]
    refine le_trans (le_of_eq ?_) (uncovFiber_le_sum_holeMass F x₀ S)
    congr 2; ext z; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, hq_iff]
  · simp_rw [hP2_eq, hfold_fiber]
    have hphi := sum_fiber_pairFactMass_eq_Phi F x₀ S hS_frozen
    dsimp only [Phi1, beta, cosPi7] at hphi ⊢
    exact hphi

end
end Wave22A.Proof

theorem OMA.solution :
    OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  Wave22A.Proof.H1_proved
