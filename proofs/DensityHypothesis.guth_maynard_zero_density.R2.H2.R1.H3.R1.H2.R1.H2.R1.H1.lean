import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1`

Unconditional proof of the centered cubic operator-Gram inequality (Guth–Maynard Lemma 4.2,
`arXiv:2405.20552`, Section 4) in unit-vector operator form:
1. Expanding `d = ∑_{n ∈ I} ‖v_n‖²` for `v_n = ∑_{t ∈ W} u(t) n^{it}` gives
   `∑_{t₁ ∈ W} star(u(t₁)) * h(t₁) = d - N`, so `(d - N)² ≤ ∑_{t₁ ∈ W} ‖h(t₁)‖²`
   by Cauchy–Schwarz against `∑_{t ∈ W} ‖u(t)‖² = 1`.
2. Pairing `v_n` with `w_n = ∑_{t₁ ∈ W} h(t₁) n^{it₁}` yields the exact identity
   `∑_{n ∈ I} star(v_n) * w_n = N * (d - N) + ∑_{t₁ ∈ W} ‖h(t₁)‖² ≥ d * (d - N)`,
   hence `d * (d - N)² ≤ ∑_{n ∈ I} ‖w_n‖²` by Cauchy–Schwarz on `I`.
3. Applying the same hollow-Gram expansion to `w_n` equates `∑_{n ∈ I} ‖w_n‖²` with
   `N * ∑_{t₁ ∈ W} ‖h(t₁)‖² + ∑_{t₁, t₂ ∈ W} Re(star(h(t₁)) * h(t₂) * H(t₁, t₂))`.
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

private lemma star_nat_cpow_diff (n : ℕ) (t₁ t₂ : ℝ) (hn : 0 < n) :
    star ((n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) =
      (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma hollow_gram_expand_complex (N : ℕ) (W : Finset ℝ) (f : ℝ → ℂ) (hN : 0 < N) :
    (((∑ n ∈ Finset.Ioc N (2 * N),
        ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) : ℝ) : ℂ) =
      (((N : ℝ) * ∑ t ∈ W, ‖f t‖ ^ 2 : ℝ) : ℂ) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          (if t₁ = t₂ then 0 else
            ∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
  let I : Finset ℕ := Finset.Ioc N (2 * N)
  have hICard : I.card = N := by
    dsimp [I]; rw [Nat.card_Ioc]; omega
  have hPoint : ∀ n ∈ I,
      ((‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
    intro n hn
    have hnPos : 0 < n := lt_trans hN (Finset.mem_Ioc.mp hn).1
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t₁ _ht₁
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t₂ _ht₂
    rw [star_mul, ← star_nat_cpow_mul_nat_cpow n t₁ t₂ hnPos]
    ring
  calc
    (((∑ n ∈ I, ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) : ℝ) : ℂ) =
        ∑ n ∈ I, ((‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    _ = ∑ n ∈ I, ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := Finset.sum_congr rfl hPoint
    _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t₁ _ht₁
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t₂ _ht₂
      rw [← Finset.mul_sum]
    _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W,
          ((if t₁ = t₂ then star (f t₁) * f t₂ *
              ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) +
            star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
              ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I))) := by
      apply Finset.sum_congr rfl
      intro t₁ _ht₁
      apply Finset.sum_congr rfl
      intro t₂ _ht₂
      by_cases hEq : t₁ = t₂ <;> simp [hEq]
    _ = (∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then star (f t₁) * f t₂ *
            ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) +
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
            ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
      simp only [Finset.sum_add_distrib]
    _ = (((N : ℝ) * ∑ t ∈ W, ‖f t‖ ^ 2 : ℝ) : ℂ) +
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
            ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
      congr 1
      have hDiag :
          (∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then star (f t₁) * f t₂ *
              ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) =
            ∑ t₁ ∈ W, ((‖f t₁‖ ^ 2 : ℝ) : ℂ) * (N : ℂ) := by
        apply Finset.sum_congr rfl
        intro t₁ ht₁
        rw [Finset.sum_ite_eq W t₁, if_pos ht₁]
        simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.cpow_zero]
        have hSumOne : (∑ _n ∈ I, (1 : ℂ)) = (N : ℂ) := by
          rw [Finset.sum_const, hICard, nsmul_eq_mul, mul_one]
        have hStarF : star (f t₁) * f t₁ = ((‖f t₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        rw [hSumOne, hStarF]
      rw [hDiag, ← Finset.sum_mul]
      push_cast
      ring

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro N V W u hN hV hDiag huNorm huL2
  dsimp only
  let I : Finset ℕ := Finset.Ioc N (2 * N)
  have hICard : I.card = N := by dsimp [I]; rw [Nat.card_Ioc]; omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
    ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
  let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
  let v : ℕ → ℂ := fun n => ∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)
  let w : ℕ → ℂ := fun n => ∑ t₁ ∈ W, h t₁ * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)
  let d : ℝ := ∑ n ∈ I, ‖v n‖ ^ 2
  have hdLower : (W.card : ℝ) * V ^ 2 / (N : ℝ) ≤ d := huL2
  have hdPos : 0 < d := by
    have h1 : 2 * (N : ℝ) < (W.card : ℝ) * V ^ 2 / (N : ℝ) := by
      rw [lt_div_iff₀ hNR]
      linarith [hDiag]
    linarith
  have hdSubHalf : (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) ≤ d - (N : ℝ) := by
    have hHalf : (N : ℝ) < (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith [hDiag]
    have hSplit : (W.card : ℝ) * V ^ 2 / (N : ℝ) =
        (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) + (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) := by ring
    linarith [hdLower, hHalf, hSplit]
  have hdSubPos : 0 < d - (N : ℝ) := by
    have hHalfPos : 0 < (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) := by
      have h1 : 0 < 2 * (N : ℝ) ^ (2 : ℕ) := by positivity
      exact div_pos (lt_trans h1 hDiag) (by positivity)
    linarith
  -- Step 1: Frequency identity for h
  have hExpandH := hollow_gram_expand_complex N W h hN
  have hFreqEq : (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
      ∑ t₁ ∈ W, ∑ t₂ ∈ W, (star (h t₁) * h t₂ * H t₁ t₂).re =
      ∑ n ∈ I, ‖w n‖ ^ 2 := by
    have hRe := congr_arg Complex.re hExpandH
    simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at hRe
    exact hRe.symm
  -- Step 2: Inner product ∑ star(u t₁) * h t₁ = d - N
  have hExpandU := hollow_gram_expand_complex N W u hN
  have hInnerUH : (∑ t₁ ∈ W, star (u t₁) * h t₁) = ((d - (N : ℝ) : ℝ) : ℂ) := by
    have hRewrite : (∑ t₁ ∈ W, ∑ t₂ ∈ W, star (u t₁) * u t₂ * H t₁ t₂) =
        ∑ t₁ ∈ W, star (u t₁) * h t₁ := by
      apply Finset.sum_congr rfl
      intro t₁ _ht₁
      dsimp [h]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t₂ _ht₂
      ring
    have hU : (d : ℂ) = (((N : ℝ) * 1 : ℝ) : ℂ) + ∑ t₁ ∈ W, star (u t₁) * h t₁ := by
      have hTmp : (d : ℂ) = (((N : ℝ) * ∑ t ∈ W, ‖u t‖ ^ 2 : ℝ) : ℂ) +
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (u t₁) * u t₂ * H t₁ t₂ := hExpandU
      rw [huNorm, hRewrite] at hTmp
      exact hTmp
    push_cast at hU ⊢
    linear_combination -hU
  -- Step 3: Cauchy-Schwarz (d - N)^2 ≤ ∑ ‖h t₁‖^2
  have hHNormLower : (d - (N : ℝ)) ^ 2 ≤ ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := by
    have h1 : d - (N : ℝ) ≤ ∑ t₁ ∈ W, ‖u t₁‖ * ‖h t₁‖ := by
      calc
        d - (N : ℝ) = |d - (N : ℝ)| := (abs_of_pos hdSubPos).symm
        _ = ‖((d - (N : ℝ) : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
        _ = ‖∑ t₁ ∈ W, star (u t₁) * h t₁‖ := by rw [hInnerUH]
        _ ≤ ∑ t₁ ∈ W, ‖star (u t₁) * h t₁‖ := norm_sum_le _ _
        _ = ∑ t₁ ∈ W, ‖u t₁‖ * ‖h t₁‖ := by
          apply Finset.sum_congr rfl
          intro t₁ _ht₁
          rw [norm_mul, norm_star]
    have hSq := pow_le_pow_left₀ hdSubPos.le h1 2
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq W (fun t => ‖u t‖) (fun t => ‖h t‖)
    rw [huNorm, one_mul] at hCS
    exact hSq.trans hCS
  -- Step 4: Inner product ∑ star(v n) * w n = N*(d - N) + ∑ ‖h t₁‖^2
  have hInnerVW : (∑ n ∈ I, star (v n) * w n) =
      (((N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
    have hStarKernel : ∀ t₁ ∈ W, ∀ t₂ ∈ W,
        (∑ n ∈ I, (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I)) =
          (if t₁ = t₂ then (N : ℂ) else 0) + star (H t₁ t₂) := by
      intro t₁ _ht₁ t₂ _ht₂
      by_cases hEq : t₁ = t₂
      · subst hEq
        simp only [H, ↓reduceIte, star_zero, add_zero, sub_self,
          Complex.ofReal_zero, zero_mul, Complex.cpow_zero]
        rw [Finset.sum_const, hICard, nsmul_eq_mul, mul_one]
      · simp only [H, hEq, ↓reduceIte, zero_add, star_sum]
        apply Finset.sum_congr rfl
        intro n hn
        exact (star_nat_cpow_diff n t₁ t₂ (lt_trans hN (Finset.mem_Ioc.mp hn).1)).symm
    have hAdjV : ∀ t₁ ∈ W,
        (∑ n ∈ I, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) =
          (N : ℂ) * star (u t₁) + star (h t₁) := by
      intro t₁ ht₁
      calc
        (∑ n ∈ I, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) =
            ∑ n ∈ I, ∑ t₂ ∈ W, star (u t₂) *
              (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I) := by
          apply Finset.sum_congr rfl
          intro n hn
          have hnPos : 0 < n := lt_trans hN (Finset.mem_Ioc.mp hn).1
          change star (∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)) *
              (n : ℂ) ^ ((t₁ : ℂ) * Complex.I) =
            ∑ t₂ ∈ W, star (u t₂) * (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I)
          rw [star_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro t₂ _ht₂
          rw [star_mul, ← star_nat_cpow_mul_nat_cpow n t₂ t₁ hnPos]
          ring
        _ = ∑ t₂ ∈ W, star (u t₂) *
              ∑ n ∈ I, (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro t₂ _ht₂
          rw [← Finset.mul_sum]
        _ = ∑ t₂ ∈ W, ((if t₁ = t₂ then star (u t₂) * (N : ℂ) else 0) +
              star (H t₁ t₂ * u t₂)) := by
          apply Finset.sum_congr rfl
          intro t₂ ht₂
          rw [hStarKernel t₁ ht₁ t₂ ht₂, mul_add, star_mul]
          by_cases hEq : t₁ = t₂ <;> simp [hEq, mul_comm]
        _ = (N : ℂ) * star (u t₁) + star (h t₁) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq W t₁, if_pos ht₁]
          have hStarH : star (h t₁) = ∑ t₂ ∈ W, star (H t₁ t₂ * u t₂) := by
            change star (∑ t₂ ∈ W, H t₁ t₂ * u t₂) = _
            exact star_sum _ _
          rw [hStarH, mul_comm]
    calc
      (∑ n ∈ I, star (v n) * w n) =
          ∑ t₁ ∈ W, (∑ n ∈ I, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * h t₁ := by
        calc
          (∑ n ∈ I, star (v n) * w n) =
              ∑ n ∈ I, ∑ t₁ ∈ W, (star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * h t₁ := by
            apply Finset.sum_congr rfl
            intro n _hn
            dsimp [w]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t₁ _ht₁
            ring
          _ = ∑ t₁ ∈ W, (∑ n ∈ I, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * h t₁ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro t₁ _ht₁
            rw [← Finset.sum_mul]
      _ = ∑ t₁ ∈ W, ((N : ℂ) * (star (u t₁) * h t₁) + ((‖h t₁‖ ^ 2 : ℝ) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro t₁ ht₁
        rw [hAdjV t₁ ht₁]
        have hStarH : star (h t₁) * h t₁ = ((‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        linear_combination hStarH
      _ = (N : ℂ) * (∑ t₁ ∈ W, star (u t₁) * h t₁) +
            ∑ t₁ ∈ W, ((‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (((N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [hInnerUH]
        push_cast
        ring
  -- Step 5: Cauchy-Schwarz d * (d - N)^2 ≤ ∑ ‖w n‖^2
  have hWSqLower : d * (d - (N : ℝ)) ^ 2 ≤ ∑ n ∈ I, ‖w n‖ ^ 2 := by
    have hValPos : 0 < (N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := by
      have h1 : 0 < (N : ℝ) * (d - (N : ℝ)) := mul_pos hNR hdSubPos
      have h2 : 0 ≤ ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := Finset.sum_nonneg (fun t _ => sq_nonneg _)
      linarith
    have hStep : d * (d - (N : ℝ)) ≤ ∑ n ∈ I, ‖v n‖ * ‖w n‖ := by
      have hAlg : d * (d - (N : ℝ)) ≤ (N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := by
        nlinarith [hHNormLower]
      calc
        d * (d - (N : ℝ)) ≤ (N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := hAlg
        _ = |(N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2| := (abs_of_pos hValPos).symm
        _ = ‖(((N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 : ℝ) : ℂ)‖ :=
          (Complex.norm_real _).symm
        _ = ‖∑ n ∈ I, star (v n) * w n‖ := by rw [hInnerVW]
        _ ≤ ∑ n ∈ I, ‖star (v n) * w n‖ := norm_sum_le _ _
        _ = ∑ n ∈ I, ‖v n‖ * ‖w n‖ := by
          apply Finset.sum_congr rfl
          intro n _hn
          rw [norm_mul, norm_star]
    have hSq := pow_le_pow_left₀ (mul_nonneg hdPos.le hdSubPos.le) hStep 2
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖v n‖) (fun n => ‖w n‖)
    have hComb : d ^ 2 * (d - (N : ℝ)) ^ 2 ≤ d * ∑ n ∈ I, ‖w n‖ ^ 2 := by
      calc
        d ^ 2 * (d - (N : ℝ)) ^ 2 = (d * (d - (N : ℝ))) ^ 2 := by ring
        _ ≤ (∑ n ∈ I, ‖v n‖ * ‖w n‖) ^ 2 := hSq
        _ ≤ d * ∑ n ∈ I, ‖w n‖ ^ 2 := hCS
    nlinarith [hdPos, hComb]
  -- Step 6: Combine with hdLower and hdSubHalf
  have hCubic : (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * (N : ℝ) ^ (3 : ℕ)) ≤
      (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, (star (h t₁) * h t₂ * H t₁ t₂).re := by
    have hSubSq : ((W.card : ℝ) * V ^ 2 / (2 * (N : ℝ))) ^ 2 ≤ (d - (N : ℝ)) ^ 2 := by
      have hLNonneg : 0 ≤ (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) := by positivity
      exact pow_le_pow_left₀ hLNonneg hdSubHalf 2
    have hProd : ((W.card : ℝ) * V ^ 2 / (N : ℝ)) *
        ((W.card : ℝ) * V ^ 2 / (2 * (N : ℝ))) ^ 2 ≤ d * (d - (N : ℝ)) ^ 2 :=
      mul_le_mul hdLower hSubSq (sq_nonneg _) hdPos.le
    have hEqLHS : (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * (N : ℝ) ^ (3 : ℕ)) =
        ((W.card : ℝ) * V ^ 2 / (N : ℝ)) *
          ((W.card : ℝ) * V ^ 2 / (2 * (N : ℝ))) ^ 2 := by
      field_simp [hNR.ne']
      ring
    rw [hEqLHS, hFreqEq]
    exact hProd.trans hWSqLower
  exact ⟨hCubic, hFreqEq⟩
