import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1`

Unconditional proof of boundary-free quartic envelope smoothing (`w(x) = (16/9)(x - 1/2)²(5/2 - x)²`):
1. `w(1/2) = w(5/2) = deriv w (1/2) = deriv w (5/2) = 0` via explicit `HasDerivAt`.
2. `1 ≤ w(n / N)` for `n ∈ Ioc N (2 * N)` and `0 ≤ w(n / N) ≤ 16 / 9` for
   `n ∈ Ioc (N / 2) ((5 * N) / 2)`.
3. Expanding the `w(n / N)`-weighted frequency energy into diagonal `∑ w(n / N) ≤ (16 / 3) * N`
   plus the smoothed hollow-Gram off-diagonal kernel completes the inequality.
-/

open Complex Finset
open scoped BigOperators

private lemma star_nat_cpow_mul_nat_cpow (n : ℕ) (t₁ t₂ : ℝ) (hn : 0 < n) :
    star ((n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * (n : ℂ) ^ ((t₂ : ℂ) * Complex.I) =
      (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC,
    Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma hasDerivAt_quartic_env (x : ℝ) :
    HasDerivAt (fun y : ℝ => (16 / 9 : ℝ) * (y - 1 / 2) ^ (2 : ℕ) * (5 / 2 - y) ^ (2 : ℕ))
      ((16 / 9 : ℝ) * (2 * (x - 1 / 2) * (5 / 2 - x) ^ (2 : ℕ) -
        2 * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x))) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y - 1 / 2) ^ (2 : ℕ)) (2 * (x - 1 / 2) ^ (1 : ℕ) * 1) x :=
    ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).pow 2
  have h2 : HasDerivAt (fun y : ℝ => (5 / 2 - y) ^ (2 : ℕ))
      (2 * (5 / 2 - x) ^ (1 : ℕ) * (-1)) x := by
    have hsub : HasDerivAt (fun y : ℝ => (5 / 2 : ℝ) - y) (0 - 1) x :=
      (hasDerivAt_const x (5 / 2 : ℝ)).sub (hasDerivAt_id x)
    exact (hsub.pow 2).congr_deriv (by ring)
  have hmul := ((h1.mul h2).const_mul (16 / 9 : ℝ)).congr_deriv
    (show (16 / 9 : ℝ) * (2 * (x - 1 / 2) ^ (1 : ℕ) * 1 * (5 / 2 - x) ^ (2 : ℕ) +
        (x - 1 / 2) ^ (2 : ℕ) * (2 * (5 / 2 - x) ^ (1 : ℕ) * (-1))) =
      (16 / 9 : ℝ) * (2 * (x - 1 / 2) * (5 / 2 - x) ^ (2 : ℕ) -
        2 * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x)) by ring)
  exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by dsimp; ring)

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1
  dsimp only
  let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
  have hw1 : w (1 / 2) = 0 := by dsimp [w]; norm_num
  have hw2 : w (5 / 2) = 0 := by dsimp [w]; norm_num
  have hdw1 : deriv w (1 / 2) = 0 := by
    rw [(hasDerivAt_quartic_env (1 / 2)).deriv]
    norm_num
  have hdw2 : deriv w (5 / 2) = 0 := by
    rw [(hasDerivAt_quartic_env (5 / 2)).deriv]
    norm_num
  refine ⟨hw1, hw2, hdw1, hdw2, ?_⟩
  intro N W f hN
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let I : Finset ℕ := Finset.Ioc N (2 * N)
  let J : Finset ℕ := Finset.Ioc (N / 2) ((5 * N) / 2)
  have hSub : I ⊆ J := by
    intro n hn
    rw [Finset.mem_Ioc] at hn ⊢
    omega
  have hwNonneg : ∀ x : ℝ, 0 ≤ w x := fun x => by dsimp [w]; positivity
  have hwGeOne : ∀ n ∈ I, 1 ≤ w ((n : ℝ) / (N : ℝ)) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hx1 : (1 : ℝ) ≤ (n : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNR]
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.le
      linarith
    have hx2 : (n : ℝ) / (N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hNR]
      exact_mod_cast hn.2
    let x : ℝ := (n : ℝ) / (N : ℝ)
    change 1 ≤ (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
    have hprod : (3 / 4 : ℝ) ≤ (x - 1 / 2) * (5 / 2 - x) := by
      have hsq : (x - 3 / 2) ^ (2 : ℕ) ≤ (1 / 2) ^ (2 : ℕ) := by
        nlinarith [hx1, hx2]
      nlinarith
    nlinarith [sq_nonneg ((x - 1 / 2) * (5 / 2 - x) - 3 / 4)]
  have hwLeTop : ∀ n ∈ J, w ((n : ℝ) / (N : ℝ)) ≤ 16 / 9 := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hloNat : N < 2 * n := by omega
    have hhiNat : 2 * n ≤ 5 * N := by omega
    have hx1 : (1 / 2 : ℝ) ≤ (n : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hNR]
      have : (N : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hloNat
      linarith
    have hx2 : (n : ℝ) / (N : ℝ) ≤ 5 / 2 := by
      rw [div_le_div_iff₀ hNR (by norm_num : (0 : ℝ) < 2)]
      have : 2 * (n : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast hhiNat
      linarith
    let x : ℝ := (n : ℝ) / (N : ℝ)
    change (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ) ≤ 16 / 9
    have hprodNonneg : 0 ≤ (x - 1 / 2) * (5 / 2 - x) := by nlinarith [hx1, hx2]
    have hprodLeOne : (x - 1 / 2) * (5 / 2 - x) ≤ 1 := by
      nlinarith [sq_nonneg (x - 3 / 2)]
    nlinarith [hprodNonneg, hprodLeOne]
  have hStep1 :
      (∑ n ∈ I, ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
        ∑ n ∈ J, w ((n : ℝ) / (N : ℝ)) *
          ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 := by
    calc
      (∑ n ∈ I, ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
          ∑ n ∈ I, w ((n : ℝ) / (N : ℝ)) *
            ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        exact le_mul_of_one_le_left (sq_nonneg _) (hwGeOne n hn)
      _ ≤ ∑ n ∈ J, w ((n : ℝ) / (N : ℝ)) *
            ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hSub
        intro n _hnJ _hnNotI
        exact mul_nonneg (hwNonneg _) (sq_nonneg _)
  have hSumW : (∑ n ∈ J, w ((n : ℝ) / (N : ℝ))) ≤ (16 / 3 : ℝ) * (N : ℝ) := by
    have hCard : J.card ≤ 3 * N := by
      dsimp [J]
      rw [Nat.card_Ioc]
      omega
    have hCardR : (J.card : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hCard
    calc
      (∑ n ∈ J, w ((n : ℝ) / (N : ℝ))) ≤ ∑ _n ∈ J, (16 / 9 : ℝ) :=
        Finset.sum_le_sum hwLeTop
      _ = (J.card : ℝ) * (16 / 9 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (N : ℝ)) * (16 / 9 : ℝ) :=
        mul_le_mul_of_nonneg_right hCardR (by norm_num)
      _ = (16 / 3 : ℝ) * (N : ℝ) := by ring
  have hExpandC :
      (((∑ n ∈ J, w ((n : ℝ) / (N : ℝ)) *
          ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) : ℝ) : ℂ) =
        (((∑ n ∈ J, w ((n : ℝ) / (N : ℝ))) * ∑ t ∈ W, ‖f t‖ ^ 2 : ℝ) : ℂ) +
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
            (if t₁ = t₂ then 0 else
              ∑ n ∈ J, ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
    have hPoint : ∀ n ∈ J,
        ((w ((n : ℝ) / (N : ℝ)) *
            ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
            (((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
              (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
      intro n hn
      have hnPos : 0 < n := Nat.pos_of_ne_zero (by have := (Finset.mem_Ioc.mp hn).1; omega)
      rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
      rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t₁ _ht₁
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t₂ _ht₂
      rw [star_mul, ← star_nat_cpow_mul_nat_cpow n t₁ t₂ hnPos]
      ring
    calc
      (((∑ n ∈ J, w ((n : ℝ) / (N : ℝ)) *
            ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) : ℝ) : ℂ) =
          ∑ n ∈ J, ((w ((n : ℝ) / (N : ℝ)) *
            ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      _ = ∑ n ∈ J, ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
            (((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
              (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := Finset.sum_congr rfl hPoint
      _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
            ∑ n ∈ J, ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
              (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t₁ _ht₁
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t₂ _ht₂
        rw [← Finset.mul_sum]
      _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W,
            ((if t₁ = t₂ then star (f t₁) * f t₂ *
                ∑ n ∈ J, ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                  (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) +
              star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
                ∑ n ∈ J, ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                  (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I))) := by
        apply Finset.sum_congr rfl
        intro t₁ _ht₁
        apply Finset.sum_congr rfl
        intro t₂ _ht₂
        by_cases hEq : t₁ = t₂ <;> simp [hEq]
      _ = (∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then star (f t₁) * f t₂ *
              ∑ n ∈ J, ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) +
            ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
              ∑ n ∈ J, ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
        simp only [Finset.sum_add_distrib]
      _ = (((∑ n ∈ J, w ((n : ℝ) / (N : ℝ))) * ∑ t ∈ W, ‖f t‖ ^ 2 : ℝ) : ℂ) +
            ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
              ∑ n ∈ J, ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
        congr 1
        have hDiag :
            (∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then star (f t₁) * f t₂ *
                ∑ n ∈ J, ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                  (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) =
              ∑ t₁ ∈ W, ((‖f t₁‖ ^ 2 : ℝ) : ℂ) *
                (((∑ n ∈ J, w ((n : ℝ) / (N : ℝ))) : ℝ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro t₁ ht₁
          rw [Finset.sum_ite_eq W t₁, if_pos ht₁]
          simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one]
          have hStarF : star (f t₁) * f t₁ = ((‖f t₁‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          rw [hStarF, Complex.ofReal_sum]
        rw [hDiag, ← Finset.sum_mul]
        push_cast
        ring
  have hRe := congr_arg Complex.re hExpandC
  simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at hRe
  have hDiagLe : (∑ n ∈ J, w ((n : ℝ) / (N : ℝ))) * (∑ t ∈ W, ‖f t‖ ^ 2) ≤
      (16 / 3 : ℝ) * (N : ℝ) * (∑ t ∈ W, ‖f t‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hSumW (Finset.sum_nonneg (fun t _ => sq_nonneg _))
  linarith [hStep1, hRe, hDiagLe]
