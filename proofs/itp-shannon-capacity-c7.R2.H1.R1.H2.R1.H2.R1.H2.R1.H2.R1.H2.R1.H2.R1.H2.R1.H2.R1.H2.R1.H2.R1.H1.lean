import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace Wave21ABlockerProof
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section

abbrev Word (n : ℕ) := Fin n → Fin 7

def cosPi7 : ℝ := Real.cos (Real.pi / 7)
def beta : ℝ := 1 / (2 * cosPi7)
def tParam : ℝ := 1 / (2 * (1 + cosPi7))

private theorem cosPi7_pos : 0 < cosPi7 := by
  unfold cosPi7
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem one_add_two_beta_pos : 0 < 1 + 2 * beta := by
  have hc := cosPi7_pos
  have hb : 0 < beta := by unfold beta; positivity
  linarith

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

def K (s : ℝ) {n : ℕ} (x a : Word n) : ℝ :=
  ∏ i, ((if a i = x i then 1 - 2 * s else 0) +
    (if a i = x i + 1 then s else 0) + (if a i = x i - 1 then s else 0))

def Klov1 (x a : Fin 7) : ℝ :=
  (if a = x then 1 else 0) + (if a = x + 1 then beta else 0) + (if a = x - 1 then beta else 0)

def Klov {n : ℕ} (x a : Word n) : ℝ := ∏ i, Klov1 (x i) (a i)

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

private def eig1 (k : Fin 7) : ℝ := 1 + 2 * beta * Real.cos (2 * Real.pi * (k : ℕ) / 7)

private theorem eig1_bounds (k : Fin 7) : 0 ≤ eig1 k ∧ eig1 k ≤ 1 + 2 * beta := by
  have hcpos := cosPi7_pos
  have hbpos : 0 < beta := by unfold beta; positivity
  have hkill : 2 * beta * cosPi7 = 1 := by
    have hc := ne_of_gt hcpos
    unfold beta; field_simp [hc]
  unfold eig1
  have hcos_le : Real.cos (2 * Real.pi * (k : ℕ) / 7) ≤ 1 := Real.cos_le_one _
  refine ⟨?_, by nlinarith⟩
  rcases k with ⟨k, hk⟩
  interval_cases k
  · simp; linarith
  · have hpos : 0 ≤ Real.cos (2 * Real.pi * 1 / 7) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> linarith [Real.pi_pos]
    dsimp; simpa using (by nlinarith : 0 ≤ 1 + 2 * beta * Real.cos (2 * Real.pi * 1 / 7))
  · have hlt : Real.cos (3 * Real.pi / 7) ≤ Real.cos (Real.pi / 7) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    have hcos_eq : Real.cos (2 * Real.pi * 2 / 7) = -Real.cos (3 * Real.pi / 7) := by
      have harg : (2 * Real.pi * 2 / 7 : ℝ) = Real.pi - 3 * Real.pi / 7 := by ring
      rw [harg, Real.cos_pi_sub]
    dsimp; rw [hcos_eq]; unfold cosPi7 at hkill; nlinarith
  · have hcos_eq : Real.cos (2 * Real.pi * 3 / 7) = -Real.cos (Real.pi / 7) := by
      have harg : (2 * Real.pi * 3 / 7 : ℝ) = Real.pi - Real.pi / 7 := by ring
      rw [harg, Real.cos_pi_sub]
    dsimp; rw [hcos_eq]; unfold cosPi7 at hkill; linarith
  · have hcos_eq : Real.cos (2 * Real.pi * 4 / 7) = -Real.cos (Real.pi / 7) := by
      have harg : (2 * Real.pi * 4 / 7 : ℝ) = Real.pi / 7 + Real.pi := by ring
      rw [harg, Real.cos_add_pi]
    dsimp; rw [hcos_eq]; unfold cosPi7 at hkill; linarith
  · have hlt : Real.cos (3 * Real.pi / 7) ≤ Real.cos (Real.pi / 7) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    have hcos_eq : Real.cos (2 * Real.pi * 5 / 7) = -Real.cos (3 * Real.pi / 7) := by
      have harg : (2 * Real.pi * 5 / 7 : ℝ) = 3 * Real.pi / 7 + Real.pi := by ring
      rw [harg, Real.cos_add_pi]
    dsimp; rw [hcos_eq]; unfold cosPi7 at hkill; nlinarith
  · have hcos_eq : Real.cos (2 * Real.pi * 6 / 7) = Real.cos (2 * Real.pi / 7) := by
      have harg : (2 * Real.pi * 6 / 7 : ℝ) = 2 * Real.pi - 2 * Real.pi / 7 := by ring
      rw [harg, Real.cos_two_pi_sub]
    have hpos : 0 ≤ Real.cos (2 * Real.pi / 7) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> linarith [Real.pi_pos]
    dsimp; rw [hcos_eq]; nlinarith

private def zeta7 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

private theorem zeta7_pow_seven : zeta7 ^ 7 = 1 := by
  unfold zeta7
  rw [← Complex.exp_nat_mul]
  have h : ((7 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 7) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private theorem zeta7_pow_mod (m n : ℕ) (h : m % 7 = n % 7) : zeta7 ^ m = zeta7 ^ n := by
  have hm : zeta7 ^ m = zeta7 ^ (m % 7) := by
    conv_lhs => rw [← Nat.div_add_mod m 7, pow_add, pow_mul, zeta7_pow_seven, one_pow, one_mul]
  have hn : zeta7 ^ n = zeta7 ^ (n % 7) := by
    conv_lhs => rw [← Nat.div_add_mod n 7, pow_add, pow_mul, zeta7_pow_seven, one_pow, one_mul]
  rw [hm, hn, h]

private theorem zeta7_pow_re (d : ℕ) :
    (zeta7 ^ d).re = Real.cos (2 * Real.pi * d / 7) := by
  unfold zeta7
  rw [← Complex.exp_nat_mul]
  have harg : ((d : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 7) =
      (((2 * Real.pi * (d : ℝ) / 7 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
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
        · have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * 1 / 7)
            le_rfl (by linarith) (by linarith)
          simpa using this
        · have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * 2 / 7)
            le_rfl (by linarith) (by linarith)
          simpa using this
        · have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * 3 / 7)
            le_rfl (by linarith) (by linarith)
          simpa using this
        · have harg : (2 * Real.pi * 4 / 7 : ℝ) = 2 * Real.pi - 2 * Real.pi * 3 / 7 := by ring
          dsimp; rw [harg, Real.cos_two_pi_sub]
          have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * 3 / 7)
            le_rfl (by linarith) (by linarith)
          simpa using this
        · have harg : (2 * Real.pi * 5 / 7 : ℝ) = 2 * Real.pi - 2 * Real.pi * 2 / 7 := by ring
          dsimp; rw [harg, Real.cos_two_pi_sub]
          have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * 2 / 7)
            le_rfl (by linarith) (by linarith)
          simpa using this
        · have harg : (2 * Real.pi * 6 / 7 : ℝ) = 2 * Real.pi - 2 * Real.pi * 1 / 7 := by ring
          dsimp; rw [harg, Real.cos_two_pi_sub]
          have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * 1 / 7)
            le_rfl (by linarith) (by linarith)
          simpa using this
      linarith
    exact (mul_eq_zero.mp hgeom).resolve_left hne

private theorem norm_zeta7 : ‖zeta7‖ = 1 := by
  unfold zeta7
  have h : 2 * Real.pi * Complex.I / 7 = ((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem zeta7_pow_ne_zero (m : ℕ) : zeta7 ^ m ≠ 0 := by
  unfold zeta7
  rw [← Complex.exp_nat_mul]
  exact Complex.exp_ne_zero _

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
  have hadd : zeta7 ^ (k : ℕ) + star (zeta7 ^ (k : ℕ)) =
      (((2 * (zeta7 ^ (k : ℕ)).re : ℝ) : ℂ)) := by
    simpa [Complex.star_def] using Complex.add_conj (zeta7 ^ (k : ℕ))
  rw [hadd, zeta7_pow_re]
  unfold eig1
  push_cast
  ring

private theorem Klov1_self (x : Fin 7) : Klov1 x x = 1 := by
  have h1 : x ≠ x + 1 := by revert x; decide
  have h2 : x ≠ x - 1 := by revert x; decide
  unfold Klov1
  simp [h1, h2]

private theorem Klov1_symm (x y : Fin 7) : Klov1 x y = Klov1 y x := by
  unfold Klov1
  have h1 : (y = x ↔ x = y) := eq_comm
  have h2 : (y = x + 1 ↔ x = y - 1) := ⟨fun h => by subst h; simp, fun h => by subst h; simp⟩
  have h3 : (y = x - 1 ↔ x = y + 1) := ⟨fun h => by subst h; simp, fun h => by subst h; simp⟩
  simp only [h1, h2, h3]
  ring

private theorem Klov_symm {n : ℕ} (x y : Word n) : Klov x y = Klov y x := by
  unfold Klov
  apply Finset.prod_congr rfl
  intro i _
  exact Klov1_symm (x i) (y i)

private theorem sum_Klov1_eq (x : Fin 7) : ∑ a : Fin 7, Klov1 x a = 1 + 2 * beta := by
  unfold Klov1
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem sum_Klov_eq {n : ℕ} (y : Word n) : ∑ a : Word n, Klov y a = (1 + 2 * beta) ^ n := by
  unfold Klov
  rw [← Fintype.prod_sum (fun i (b : Fin 7) => Klov1 (y i) b)]
  simp_rw [sum_Klov1_eq]
  simp

private theorem Klov1_fourier (x a : Fin 7) :
    (Klov1 x a : ℂ) = (1 / 7 : ℂ) *
      ∑ k : Fin 7, (eig1 k : ℂ) * (zeta7 ^ ((k : ℕ) * (a : ℕ)) * star (zeta7 ^ ((k : ℕ) * (x : ℕ)))) := by
  have hm0 : ((a : ℕ) + 6 * (x : ℕ)) % 7 = ((a - x : Fin 7) : ℕ) % 7 := by
    revert x a; decide
  have hm1 : (1 + ((a - x : Fin 7) : ℕ)) % 7 = ((a - (x - 1) : Fin 7) : ℕ) % 7 := by
    revert x a; decide
  have hm2 : (6 + ((a - x : Fin 7) : ℕ)) % 7 = ((a - (x + 1) : Fin 7) : ℕ) % 7 := by
    revert x a; decide
  have hterm (k : Fin 7) :
      (eig1 k : ℂ) * (zeta7 ^ ((k : ℕ) * (a : ℕ)) * star (zeta7 ^ ((k : ℕ) * (x : ℕ)))) =
      zeta7 ^ ((k : ℕ) * ((a - x : Fin 7) : ℕ)) +
      (beta : ℂ) * zeta7 ^ ((k : ℕ) * ((a - (x - 1) : Fin 7) : ℕ)) +
      (beta : ℂ) * zeta7 ^ ((k : ℕ) * ((a - (x + 1) : Fin 7) : ℕ)) := by
    rw [eig1_eq_zeta, star_zeta7_pow]
    have hpow0 : zeta7 ^ ((k : ℕ) * (a : ℕ)) * zeta7 ^ (6 * ((k : ℕ) * (x : ℕ))) =
        zeta7 ^ ((k : ℕ) * ((a - x : Fin 7) : ℕ)) := by
      rw [← pow_add]
      apply zeta7_pow_mod
      have harg : (k : ℕ) * (a : ℕ) + 6 * ((k : ℕ) * (x : ℕ)) = (k : ℕ) * ((a : ℕ) + 6 * (x : ℕ)) := by ring
      rw [harg, Nat.mul_mod, hm0, ← Nat.mul_mod]
    have hpow1 : zeta7 ^ (k : ℕ) * zeta7 ^ ((k : ℕ) * ((a - x : Fin 7) : ℕ)) =
        zeta7 ^ ((k : ℕ) * ((a - (x - 1) : Fin 7) : ℕ)) := by
      rw [← pow_add]
      apply zeta7_pow_mod
      have harg : (k : ℕ) + (k : ℕ) * ((a - x : Fin 7) : ℕ) = (k : ℕ) * (1 + ((a - x : Fin 7) : ℕ)) := by ring
      rw [harg, Nat.mul_mod, hm1, ← Nat.mul_mod]
    have hpow2 : zeta7 ^ (6 * (k : ℕ)) * zeta7 ^ ((k : ℕ) * ((a - x : Fin 7) : ℕ)) =
        zeta7 ^ ((k : ℕ) * ((a - (x + 1) : Fin 7) : ℕ)) := by
      rw [← pow_add]
      apply zeta7_pow_mod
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
  unfold chi
  exact map_prod (starRingEnd ℂ) (fun i => zeta7 ^ ((c i : ℕ) * (x i : ℕ))) Finset.univ

private theorem Klov_fourier {n : ℕ} (x a : Word n) :
    (Klov x a : ℂ) = (1 / 7 : ℂ) ^ n * ∑ c : Word n, (eig c : ℂ) * chi c a * star (chi c x) := by
  unfold Klov
  rw [Complex.ofReal_prod]
  simp_rw [Klov1_fourier]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.prod_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  unfold eig
  rw [star_chi, Complex.ofReal_prod]
  unfold chi
  simp_rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  ring

private theorem chi_ortho {n : ℕ} (c1 c2 : Word n) :
    ∑ a : Word n, chi c1 a * star (chi c2 a) = if c1 = c2 then (7 : ℂ) ^ n else 0 := by
  have hterm (a : Word n) :
      chi c1 a * star (chi c2 a) =
      ∏ i : Fin n, (zeta7 ^ ((c1 i : ℕ) * (a i : ℕ)) * star (zeta7 ^ ((c2 i : ℕ) * (a i : ℕ)))) := by
    rw [star_chi]
    unfold chi
    rw [← Finset.prod_mul_distrib]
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
    have hne : ∃ i, c1 i ≠ c2 i := by
      by_contra hall
      push Not at hall
      exact hc (funext hall)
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
      intro x
      rw [mul_left_comm (u x : ℂ) ((1 / 7 : ℂ) ^ n), Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      ring
    simp_rw [hswap, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    have hx : (eig c : ℂ) * uhat u c * chi c a =
        ∑ x : Word n, (u x : ℂ) * star (chi c x) * ((eig c : ℂ) * chi c a) := by
      unfold uhat
      rw [mul_comm (eig c : ℂ), Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    exact hx.symm
  have hstar_sum (a : Word n) :
      star ((∑ x : Word n, u x * Klov x a : ℝ) : ℂ) =
      (1 / 7 : ℂ) ^ n * ∑ c : Word n, (eig c : ℂ) * star (uhat u c) * star (chi c a) := by
    rw [hlin a]
    simp only [star_mul, star_sum, star_pow, Complex.star_def, map_div₀, map_one, map_ofNat,
      Complex.conj_ofReal]
    rw [mul_comm _ ((1 / 7 : ℂ) ^ n)]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    ring
  have hc_eq :
      ((∑ a : Word n, (∑ x : Word n, u x * Klov x a) ^ 2 : ℝ) : ℂ) =
      (((1 / 7 : ℝ) ^ n * ∑ c : Word n, (eig c) ^ 2 * Complex.normSq (uhat u c) : ℝ) : ℂ) := by
    have hlhs :
        ((∑ a : Word n, (∑ x : Word n, u x * Klov x a) ^ 2 : ℝ) : ℂ) =
        ∑ a : Word n, ((∑ x : Word n, u x * Klov x a : ℝ) : ℂ) *
          star ((∑ x : Word n, u x * Klov x a : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp [sq]
    rw [hlhs]
    simp_rw [hstar_sum, hlin]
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
        rw [hm1]
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c' _
        ring
      simp_rw [hp1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c' _
      rw [← Finset.mul_sum]
    rw [hprod]
    simp_rw [chi_ortho]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsq : ∀ c : Word n, uhat u c * star (uhat u c) = (Complex.normSq (uhat u c) : ℂ) := by
      intro c
      simpa [mul_comm, Complex.star_def] using (Complex.mul_conj (uhat u c))
    have hconst : (1 / 7 : ℂ) ^ n * (1 / 7 : ℂ) ^ n * (7 : ℂ) ^ n = (1 / 7 : ℂ) ^ n := by
      have h7 : ((1 / 7 : ℂ) ^ n * (7 : ℂ) ^ n) = 1 := by
        rw [← mul_pow]; norm_num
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
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _; ring
      _ = (1 / 7 : ℂ) ^ n * ∑ c : Word n, (((eig c) ^ 2 * Complex.normSq (uhat u c) : ℝ) : ℂ) := by
          rw [hconst]
          congr 1
          apply Finset.sum_congr rfl
          intro c _
          rw [hsq c]
          push_cast; ring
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
      intro x y
      simp only [Complex.ofReal_mul]
      rw [Klov_fourier x y, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _; ring
    simp only [Complex.ofReal_sum]
    simp_rw [hsub]
    have hfac : (∑ x : Word n, ∑ y : Word n, (1 / 7 : ℂ) ^ n * ∑ c : Word n,
        (eig c : ℂ) * (((u x : ℂ) * star (chi c x)) * ((u y : ℂ) * chi c y))) =
      (1 / 7 : ℂ) ^ n * ∑ c : Word n, (eig c : ℂ) *
        ((∑ x : Word n, (u x : ℂ) * star (chi c x)) * (∑ y : Word n, (u y : ℂ) * chi c y)) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      have hcomm1 : (∑ x : Word n, ∑ c : Word n, ∑ y : Word n,
          (eig c : ℂ) * (((u x : ℂ) * star (chi c x)) * ((u y : ℂ) * chi c y))) =
          ∑ x : Word n, ∑ y : Word n, ∑ c : Word n,
          (eig c : ℂ) * (((u x : ℂ) * star (chi c x)) * ((u y : ℂ) * chi c y)) := by
        apply Finset.sum_congr rfl
        intro x _; exact Finset.sum_comm
      rw [← hcomm1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      have hf : ∀ x : Word n, (∑ y : Word n, (eig c : ℂ) * (((u x : ℂ) * star (chi c x)) * ((u y : ℂ) * chi c y))) =
          (eig c : ℂ) * ((u x : ℂ) * star (chi c x)) * (∑ y : Word n, (u y : ℂ) * chi c y) := by
        intro x
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _; ring
      simp_rw [hf, ← Finset.sum_mul]
      have hf2 : ∑ x : Word n, (eig c : ℂ) * ((u x : ℂ) * star (chi c x)) =
          (eig c : ℂ) * ∑ x : Word n, (u x : ℂ) * star (chi c x) := by
        rw [Finset.mul_sum]
      rw [hf2, mul_assoc]
    rw [hfac]
    have hrhs_c : (((1 / 7 : ℝ) ^ n * ∑ c : Word n, eig c * Complex.normSq (uhat u c) : ℝ) : ℂ) =
        (1 / 7 : ℂ) ^ n * ∑ c : Word n, ((eig c : ℂ) * (Complex.normSq (uhat u c) : ℂ)) := by
      push_cast; rfl
    rw [hrhs_c]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    have hs1 : ∑ x : Word n, (u x : ℂ) * star (chi c x) = uhat u c := rfl
    have hs2 : ∑ y : Word n, (u y : ℂ) * chi c y = star (uhat u c) := by
      unfold uhat
      rw [star_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp [Complex.conj_ofReal]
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
    apply Finset.sum_le_sum
    intro c _
    have hns : 0 ≤ Complex.normSq (uhat u c) := Complex.normSq_nonneg _
    have ⟨hlo, hhi⟩ := eig_bounds c
    have hsq : (eig c) ^ 2 ≤ (1 + 2 * beta) ^ n * eig c := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq hns
  have hrhs :
      (1 / 7 : ℝ) ^ n * ∑ c : Word n, ((1 + 2 * beta) ^ n * eig c) * Complex.normSq (uhat u c) =
      (1 + 2 * beta) ^ n * ((1 / 7 : ℝ) ^ n * ∑ c : Word n, eig c * Complex.normSq (uhat u c)) := by
    have hlin : ∑ c : Word n, ((1 + 2 * beta) ^ n * eig c) * Complex.normSq (uhat u c) =
        (1 + 2 * beta) ^ n * ∑ c : Word n, eig c * Complex.normSq (uhat u c) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _; ring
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
    have h1 : ∀ x : Word n, (∑ y : Word n, Klov x y * u x * u y) =
        u x * ∑ y ∈ S, Klov x y := by
      intro x
      have hx : ∀ y : Word n, Klov x y * u x * u y = u x * (u y * Klov x y) := fun y => by ring
      simp_rw [hx, ← Finset.mul_sum]
      congr 1
      simp only [u, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [h1]
    have h2 : ∑ x : Word n, u x * ∑ y ∈ S, Klov x y = ∑ x ∈ S, ∑ y ∈ S, Klov x y := by
      simp only [u, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h2]
    have hdiag : ∀ x ∈ S, ∑ y ∈ S, Klov x y = 1 := by
      intro x hx
      rw [← Finset.sum_erase_add _ _ hx]
      have hzero : ∑ y ∈ S.erase x, Klov x y = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        have hmem := Finset.mem_erase.mp hy
        exact hS x hx y hmem.2 hmem.1.symm
      rw [hzero, zero_add]
      unfold Klov
      simp_rw [Klov1_self]
      simp
    rw [Finset.sum_congr rfl hdiag]
    simp
  have hklov := klov_quad_le u
  simp_rw [hUq] at hklov
  rw [hQ] at hklov
  have hUsum : ∑ a : Word n, ∑ y ∈ S, Klov y a = (1 + 2 * beta) ^ n * (S.card : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [sum_Klov_eq]
    simp [mul_comm]
  have hexp : ∑ a : Word n, (∑ y ∈ S, Klov y a - 1) ^ 2 =
      ∑ a : Word n, (∑ y ∈ S, Klov y a) ^ 2 - 2 * ∑ a : Word n, (∑ y ∈ S, Klov y a) + (7 : ℝ) ^ n := by
    have ht : ∀ a : Word n, (∑ y ∈ S, Klov y a - 1) ^ 2 =
        (∑ y ∈ S, Klov y a) ^ 2 - 2 * (∑ y ∈ S, Klov y a) + 1 := fun a => by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  rw [hexp, hUsum]
  linarith

private def fiber {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n) : Finset (Word n) :=
  Finset.univ.filter (fun a : Word n => ∀ i ∈ F, a i = x₀ i)

private theorem fiber_coverage_variance {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n) (S : Finset (Word n))
    (hS_frozen : ∀ y ∈ S, ∀ i ∈ F, y i = x₀ i)
    (hS_indep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → Klov y z = 0) :
    ∑ a ∈ fiber F x₀, ((1 + 2 * beta) ^ n * ∑ y ∈ S, K tParam y a - 1) ^ 2 ≤
      (7 : ℝ) ^ (n - F.card) - (1 + 2 * beta) ^ (n - F.card) * (S.card : ℝ) := by
  simp_rw [Finset.mul_sum, scale_K_eq_Klov]
  let m := Fintype.card {i : Fin n // i ∉ F}
  have hm : m = n - F.card := by
    simp [m, Fintype.card_subtype_compl]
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
    intro v w
    unfold Klov
    have hsplit := Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
      (p := fun i : Fin n => i ∈ F) (f := fun i => Klov1 ((lift v) i) ((lift w) i))
    rw [← hsplit]
    have hF1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ F), Klov1 ((lift v) i) ((lift w) i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hmi : i ∈ F := (Finset.mem_filter.mp hi).2
      simp [lift, hmi, Klov1_self]
    rw [hF1, one_mul]
    symm
    refine Finset.prod_bij (fun (j : Fin m) _ => (e j).1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e j).2⟩
    · intro j1 _ j2 _ hjeq
      exact e.injective (Subtype.ext hjeq)
    · intro i hi
      have hni : i ∉ F := (Finset.mem_filter.mp hi).2
      refine ⟨e.symm ⟨i, hni⟩, Finset.mem_univ _, ?_⟩
      simp
    · intro j _
      simp [lift, (e j).2]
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
    · intro v _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [lift, hi]⟩
    · intro v1 _ v2 _ hv
      have := congr_arg proj hv
      rwa [hproj_lift v1, hproj_lift v2] at this
    · intro a ha
      refine ⟨proj a, Finset.mem_univ _, ?_⟩
      exact hlift_proj a (Finset.mem_filter.mp ha).2
    · intro v _
      congr 1
      have hinj : Set.InjOn proj ↑S := by
        intro y hy z hz hpeq
        have := congr_arg lift hpeq
        rwa [hlift_proj y (hS_frozen y hy), hlift_proj z (hS_frozen z hz)] at this
      rw [Finset.sum_image hinj]
      congr 1
      apply Finset.sum_congr rfl
      intro y hy
      rw [← hKlov_lift (proj y) v, hlift_proj y (hS_frozen y hy)]
  rw [hsum_fiber, ← hm, ← hS'_card]
  exact lovasz_coverage_variance S' hS'_indep

private abbrev adj1 (x y : Fin 7) : Prop := y = x ∨ y = x + 1 ∨ y = x - 1

private theorem Klov1_eq_zero_of_not_adj1 {x y : Fin 7} (h : ¬ adj1 x y) : Klov1 x y = 0 := by
  unfold adj1 at h
  push Not at h
  unfold Klov1
  simp [h.1, h.2.1, h.2.2]

private theorem Klov_eq_zero_of_exists_not_adj1 {n : ℕ} {x y : Word n}
    (h : ∃ i : Fin n, ¬ adj1 (x i) (y i)) : Klov x y = 0 := by
  rcases h with ⟨i, hi⟩
  unfold Klov
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Klov1_eq_zero_of_not_adj1 hi)

theorem fiber_local_blocker_coverage {n : ℕ} (F : Finset (Fin n)) (x₀ : Word n)
    (S : Finset (Word n)) (B : Finset (Word n)) (M : Word n → Finset (Word n))
    (hS_frozen : ∀ y ∈ S, ∀ i ∈ F, x₀ i = y i)
    (hS_ind : (strongPow (cycleGraph 7) n).IsIndepSet (S : Set _))
    (hB : B ⊆ fiber F x₀)
    (hM_sub : ∀ a ∈ B, M a ⊆ S)
    (hM_cover : ∀ a ∈ B, ∀ y ∈ S, (∀ i : Fin n, adj1 (a i) (y i)) → y ∈ M a) :
    ∑ a ∈ B, ((1 + 2 * beta) ^ n * ∑ u ∈ M a, K tParam u a - 1) ^ 2 ≤
      (7 : ℝ) ^ (n - F.card) - (1 + 2 * beta) ^ (n - F.card) * (S.card : ℝ) := by
  have hS_indep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → Klov y z = 0 := by
    intro y hy z hz hyz
    have hna : ¬ (strongPow (cycleGraph 7) n).Adj y z := hS_ind hy hz hyz
    have hex : ∃ i : Fin n, y i ≠ z i ∧ ¬ (cycleGraph 7).Adj (y i) (z i) := by
      by_contra hall
      apply hna
      refine ⟨hyz, fun i => ?_⟩
      by_cases he : y i = z i
      · exact Or.inl he
      · exact Or.inr (by_contra fun hc => hall ⟨i, he, hc⟩)
    rcases hex with ⟨i, hne, hna1⟩
    apply Klov_eq_zero_of_exists_not_adj1
    refine ⟨i, ?_⟩
    intro hadj
    rcases hadj with h0 | h1 | h2
    · exact hne h0.symm
    · apply hna1; rw [SimpleGraph.cycleGraph_adj']; right; rw [h1]; simp
    · apply hna1; rw [SimpleGraph.cycleGraph_adj']; left; rw [h2]; simp
  have hblocker_eq : ∀ a ∈ B, ∑ u ∈ M a, K tParam u a = ∑ y ∈ S, K tParam y a := by
    intro a ha
    apply Finset.sum_subset (hM_sub a ha)
    intro y hyS hyM
    have hnot : ¬ ∀ i : Fin n, adj1 (a i) (y i) := fun hall => hyM (hM_cover a ha y hyS hall)
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    have hi' : ¬ adj1 (a i) (y i) := by unfold adj1; push Not; exact hi
    have hK0 : Klov y a = 0 := by
      rw [Klov_symm]
      exact Klov_eq_zero_of_exists_not_adj1 ⟨i, hi'⟩
    have hsc := scale_K_eq_Klov y a
    rw [hK0] at hsc
    have hpos : (1 + 2 * beta) ^ n ≠ 0 := ne_of_gt (pow_pos one_add_two_beta_pos n)
    exact (mul_eq_zero.mp hsc).resolve_left hpos
  have hrewrite :
      ∑ a ∈ B, ((1 + 2 * beta) ^ n * ∑ u ∈ M a, K tParam u a - 1) ^ 2 =
      ∑ a ∈ B, ((1 + 2 * beta) ^ n * ∑ y ∈ S, K tParam y a - 1) ^ 2 := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [hblocker_eq a ha]
  rw [hrewrite]
  have hsub :
      ∑ a ∈ B, ((1 + 2 * beta) ^ n * ∑ y ∈ S, K tParam y a - 1) ^ 2 ≤
      ∑ a ∈ fiber F x₀, ((1 + 2 * beta) ^ n * ∑ y ∈ S, K tParam y a - 1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => sq_nonneg _)
  exact hsub.trans (fiber_coverage_variance F x₀ S (fun y hy i hi => (hS_frozen y hy i hi).symm) hS_indep)

end
end Wave21ABlockerProof

theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n S B F x M hS hF hBM
  refine Wave21ABlockerProof.fiber_local_blocker_coverage F x S B M hF hS ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ((hBM a ha).1 i hi)⟩
  · exact fun a ha => (hBM a ha).2.1
  · intro a ha y hy h
    refine (hBM a ha).2.2 y hy (fun i => ?_)
    rcases h i with h0 | h1 | h2
    · exact Or.inl h0.symm
    · exact Or.inr (Or.inr (by rw [h1]; simp))
    · exact Or.inr (Or.inl (by rw [h2]; simp))
