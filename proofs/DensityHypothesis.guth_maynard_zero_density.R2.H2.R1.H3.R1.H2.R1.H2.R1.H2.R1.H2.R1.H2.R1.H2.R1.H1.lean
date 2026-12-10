import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `TT*` Hollow-Gram Operator Duality

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`:
1. Splits the hollow-Gram image `h(t₁) = P(t₁) - N · u(t₁)` where `P(t₁) = ∑_{n ∈ I} c_n n^{-it₁}`
   and `c_n = ∑_{t₂ ∈ W} u(t₂) n^{it₂}` (`I = Ioc N (2 * N)`).
2. Uses exact Parseval / Fubini transpose identity `∑_{n ∈ I} ‖c_n‖² = ∑_{t ∈ W} Re(star(u(t)) * P(t))`
   plus Cauchy–Schwarz on `∑_{t ∈ W} ‖u(t)‖² = 1` to obtain `(∑_{n ∈ I} ‖c_n‖²)² ≤ ∑_{t ∈ W} ‖P(t)‖²`.
3. Combines with the linear mean-value bound `∑_{t ∈ W} ‖P(t)‖² ≤ K_MV ∑_{n ∈ I} ‖c_n‖²` to deduce
   `∑_{n ∈ I} ‖c_n‖² ≤ K_MV`, `∑_{t ∈ W} ‖P(t)‖² ≤ K_MV²`, and via parallelogram
   `‖P(t₁) - N u(t₁)‖² ≤ 2 ‖P(t₁)‖² + 2 N² ‖u(t₁)‖²` concludes `∑_{t₁ ∈ W} ‖h(t₁)‖² ≤ 2 K_MV² + 2 N²`.
-/

open Complex Finset
open scoped BigOperators

private lemma star_natCast_cpow_mul_I (n : ℕ) (hn : 0 < n) (t : ℝ) :
    star ((n : ℂ) ^ ((t : ℂ) * Complex.I)) = (n : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
  have hnRPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnNe : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnNe, Complex.cpow_def_of_ne_zero hnNe]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hnRPos.le]
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  congr 2
  simp [Complex.conj_ofReal]

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N K_MV W u hNPos hKMV huNorm hMV
  dsimp only
  let I := Finset.Ioc N (2 * N)
  let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
    ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
  let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
  let c : ℕ → ℂ := fun n => ∑ t₂ ∈ W, u t₂ * (n : ℂ) ^ ((t₂ : ℂ) * Complex.I)
  let P : ℝ → ℂ := fun t₁ => ∑ n ∈ I, c n * (n : ℂ) ^ (-((t₁ : ℂ) * Complex.I))
  have hICard : I.card = N := by simp [I]; omega
  -- 1. Decomposition `h t₁ = P t₁ - (N : ℂ) * u t₁` for every `t₁ ∈ W`
  have hDecomp : ∀ t₁ ∈ W, h t₁ = P t₁ - (N : ℂ) * u t₁ := by
    intro t₁ ht₁
    have hPExpand : P t₁ = ∑ t₂ ∈ W,
        (∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) * u t₂ := by
      dsimp [P, c]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t₂ _
      apply Finset.sum_congr rfl
      intro n hn
      have hnPos : 0 < n := lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp hn).1
      have hnNe : (n : ℂ) ≠ 0 := by exact_mod_cast hnPos.ne'
      have hExpEq : ((t₂ - t₁ : ℝ) : ℂ) * Complex.I =
          (t₂ : ℂ) * Complex.I + (-((t₁ : ℂ) * Complex.I)) := by
        push_cast; ring
      rw [hExpEq, Complex.cpow_add _ _ hnNe]
      ring
    rw [hPExpand]
    dsimp [h, H]
    have hDiagTerm :
        ∑ t₂ ∈ W,
          ((if t₁ = t₂ then (0 : ℂ) else
              ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) * u t₂ -
            (∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) * u t₂) =
          -((N : ℂ) * u t₁) := by
      have hSingle : ∀ t₂ ∈ W,
          ((if t₁ = t₂ then (0 : ℂ) else
              ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) * u t₂ -
            (∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) * u t₂) =
          if t₂ = t₁ then -((N : ℂ) * u t₁) else 0 := by
        intro t₂ _
        by_cases hEq : t₂ = t₁
        · subst hEq
          simp only [↓reduceIte, zero_mul, zero_sub, sub_self, Complex.ofReal_zero, zero_mul]
          have hOnes : (∑ n ∈ I, (n : ℂ) ^ (0 : ℂ)) = (N : ℂ) := by
            simp [hICard]
          rw [hOnes]
        · have hNe' : t₁ ≠ t₂ := Ne.symm hEq
          simp [hEq, hNe']
      rw [Finset.sum_congr rfl hSingle, Finset.sum_ite_eq' W t₁]
      simp [ht₁]
    -- Rearrange `h - P = -N * u` into `h = P - N * u`
    have hDiffEq : (∑ t₂ ∈ W,
        (if t₁ = t₂ then (0 : ℂ) else
          ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) * u t₂) -
        (∑ t₂ ∈ W,
          (∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) * u t₂) =
        -((N : ℂ) * u t₁) := by
      rwa [← Finset.sum_sub_distrib]
    linear_combination hDiffEq
  -- 2. Parseval transpose identity: `∑_{n ∈ I} ‖c n‖² = ∑_{t ∈ W} (star (u t) * P t).re`
  have hTranspose : ∑ n ∈ I, ‖c n‖ ^ 2 = ∑ t ∈ W, (star (u t) * P t).re := by
    have hNormTerm : ∀ n ∈ I, ‖c n‖ ^ 2 = (star (c n) * c n).re := by
      intro n _
      have h := congr_arg Complex.re (@Complex.normSq_eq_conj_mul_self (c n))
      rwa [Complex.ofReal_re, ← Complex.sq_norm, ← Complex.star_def] at h
    rw [Finset.sum_congr rfl hNormTerm, ← Complex.re_sum]
    have hComplexEq : ∑ n ∈ I, star (c n) * c n = ∑ t ∈ W, star (u t) * P t := by
      trans ∑ n ∈ I, ∑ t ∈ W, star (u t) * (c n * (n : ℂ) ^ (-((t : ℂ) * Complex.I)))
      · apply Finset.sum_congr rfl
        intro n hn
        have hnPos : 0 < n := lt_of_le_of_lt (Nat.zero_le N) (Finset.mem_Ioc.mp hn).1
        dsimp [c]
        rw [← Complex.star_def, star_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        rw [star_mul', star_natCast_cpow_mul_I n hnPos t]
        ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        dsimp [P]
        rw [Finset.mul_sum]
    rw [hComplexEq, Complex.re_sum]
  -- 3. Deduce `∑_{n ∈ I} ‖c n‖² ≤ K_MV` and `∑_{t ∈ W} ‖P t‖² ≤ K_MV²`
  let E_c : ℝ := ∑ n ∈ I, ‖c n‖ ^ 2
  have hEcNN : 0 ≤ E_c := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCS1 : E_c ≤ ∑ t ∈ W, ‖u t‖ * ‖P t‖ := by
    dsimp [E_c]
    rw [hTranspose]
    apply Finset.sum_le_sum
    intro t _
    calc
      (star (u t) * P t).re ≤ ‖star (u t) * P t‖ := Complex.re_le_norm _
      _ = ‖u t‖ * ‖P t‖ := by rw [norm_mul, norm_star]
  have hCS2 : E_c ^ 2 ≤ ∑ t ∈ W, ‖P t‖ ^ 2 := by
    have hSq := (pow_le_pow_left₀ hEcNN hCS1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq W (fun t => ‖u t‖) (fun t => ‖P t‖))
    rwa [huNorm, one_mul] at hSq
  have hPMV : ∑ t ∈ W, ‖P t‖ ^ 2 ≤ K_MV * E_c := hMV c
  have hEcLe : E_c ≤ K_MV := by
    rcases eq_or_lt_of_le hEcNN with h0 | hPos
    · linarith
    · have hSqLe : E_c * E_c ≤ K_MV * E_c := by linarith [hCS2, hPMV, sq E_c]
      exact le_of_mul_le_mul_right hSqLe hPos
  have hPLe : ∑ t ∈ W, ‖P t‖ ^ 2 ≤ K_MV ^ (2 : ℕ) :=
    hPMV.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hEcLe hKMV)
  -- 4. Parallelogram bound `‖P t₁ - N * u t₁‖² ≤ 2 ‖P t₁‖² + 2 N² ‖u t₁‖²`
  have hPara : ∀ t₁ ∈ W, ‖h t₁‖ ^ 2 ≤ 2 * ‖P t₁‖ ^ 2 + 2 * (N : ℝ) ^ (2 : ℕ) * ‖u t₁‖ ^ 2 := by
    intro t₁ ht₁
    rw [hDecomp t₁ ht₁]
    have hTri : ‖P t₁ - (N : ℂ) * u t₁‖ ≤ ‖P t₁‖ + ‖(N : ℂ) * u t₁‖ := norm_sub_le _ _
    have hSq1 : ‖P t₁ - (N : ℂ) * u t₁‖ ^ 2 ≤ (‖P t₁‖ + ‖(N : ℂ) * u t₁‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hTri 2
    have hNormNu : ‖(N : ℂ) * u t₁‖ = (N : ℝ) * ‖u t₁‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [hNormNu] at hSq1
    have hAMGM : 0 ≤ (‖P t₁‖ - (N : ℝ) * ‖u t₁‖) ^ 2 := sq_nonneg _
    nlinarith
  calc
    ∑ t₁ ∈ W, ‖h t₁‖ ^ 2
      ≤ ∑ t₁ ∈ W, (2 * ‖P t₁‖ ^ 2 + 2 * (N : ℝ) ^ (2 : ℕ) * ‖u t₁‖ ^ 2) :=
        Finset.sum_le_sum hPara
    _ = 2 * (∑ t₁ ∈ W, ‖P t₁‖ ^ 2) + 2 * (N : ℝ) ^ (2 : ℕ) * (∑ t₁ ∈ W, ‖u t₁‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * K_MV ^ (2 : ℕ) + 2 * (N : ℝ) ^ (2 : ℕ) * 1 := by
        rw [huNorm]
        linarith
    _ = 2 * K_MV ^ (2 : ℕ) + 2 * (N : ℝ) ^ (2 : ℕ) := by ring
