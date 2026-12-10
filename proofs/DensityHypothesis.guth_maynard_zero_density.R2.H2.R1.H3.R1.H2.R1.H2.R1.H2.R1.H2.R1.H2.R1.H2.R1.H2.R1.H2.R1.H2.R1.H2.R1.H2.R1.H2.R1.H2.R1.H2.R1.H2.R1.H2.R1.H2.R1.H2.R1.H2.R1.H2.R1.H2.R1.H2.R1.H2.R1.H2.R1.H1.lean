import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Non-Backtracking Hollow 6-Cycle Isolation & Scissors Elimination of Degenerate Collisions (`|W'| ≶ N^(6/5)`)

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`).
-/

open Complex Finset
open scoped BigOperators

private lemma star_mul_self_eq_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ (2 : ℕ) : ℝ) : ℂ) ∧ z * star z = ((‖z‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
  have h1 : star z * z = ((‖z‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  exact ⟨h1, by rw [mul_comm, h1]⟩

private lemma norm_add_sq_le_two (z w : ℂ) :
    ‖z + w‖ ^ (2 : ℕ) ≤ 2 * ‖z‖ ^ (2 : ℕ) + 2 * ‖w‖ ^ (2 : ℕ) := by
  have h1 : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
  have h2 : ‖z + w‖ ^ (2 : ℕ) ≤ (‖z‖ + ‖w‖) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

private lemma cubic_entry_split {W₁ W₂ : Finset ℝ} (A : ℝ → ℝ → ℂ)
    {t₁ s₃ : ℝ} (ht₁ : t₁ ∈ W₁) (hs₃ : s₃ ∈ W₂) :
    (∑ s₂ ∈ W₂, ∑ t₂ ∈ W₁, A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃) =
      (A t₁ s₃ * (((∑ t₂ ∈ W₁, ‖A t₂ s₃‖ ^ (2 : ℕ)) +
        (∑ s₂ ∈ W₂.erase s₃, ‖A t₁ s₂‖ ^ (2 : ℕ)) : ℝ) : ℂ)) +
      (∑ s₂ ∈ W₂.erase s₃, ∑ t₂ ∈ W₁.erase t₁, A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃) := by
  rw [← Finset.add_sum_erase W₂ _ hs₃]
  have hFirst : (∑ t₂ ∈ W₁, A t₁ s₃ * star (A t₂ s₃) * A t₂ s₃) =
      A t₁ s₃ * (((∑ t₂ ∈ W₁, ‖A t₂ s₃‖ ^ (2 : ℕ) : ℝ) : ℂ)) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t₂ _ => ?_)
    rw [mul_assoc, (star_mul_self_eq_norm_sq (A t₂ s₃)).1]; push_cast; rfl
  have hSecond :
      (∑ s₂ ∈ W₂.erase s₃, ∑ t₂ ∈ W₁, A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃) =
      A t₁ s₃ * (((∑ s₂ ∈ W₂.erase s₃, ‖A t₁ s₂‖ ^ (2 : ℕ) : ℝ) : ℂ)) +
        (∑ s₂ ∈ W₂.erase s₃, ∑ t₂ ∈ W₁.erase t₁, A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃) := by
    have hInner : ∀ s₂ ∈ W₂.erase s₃,
        (∑ t₂ ∈ W₁, A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃) =
        A t₁ s₃ * ((‖A t₁ s₂‖ ^ (2 : ℕ) : ℝ) : ℂ) +
          (∑ t₂ ∈ W₁.erase t₁, A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃) := by
      intro s₂ _
      rw [← Finset.add_sum_erase W₁ _ ht₁, (star_mul_self_eq_norm_sq (A t₁ s₂)).2, mul_comm]
    rw [Finset.sum_congr rfl hInner, Finset.sum_add_distrib]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  rw [hFirst, hSecond]
  push_cast
  ring

private lemma deg_norm_scaled_le (N : ℕ) (W₁ W₂ : Finset ℝ) (A : ℝ → ℝ → ℂ) (t₁ s₃ : ℝ) :
    (N : ℝ) ^ (3 : ℕ) *
      ‖A t₁ s₃ * (((∑ t₂ ∈ W₁, ‖A t₂ s₃‖ ^ (2 : ℕ)) +
        (∑ s₂ ∈ W₂.erase s₃, ‖A t₁ s₂‖ ^ (2 : ℕ)) : ℝ) : ℂ)‖ ≤
    ‖((N : ℝ) : ℂ) * A t₁ s₃‖ *
      ((∑ t₂ ∈ W₁, ‖((N : ℝ) : ℂ) * A t₂ s₃‖ ^ (2 : ℕ)) +
        (∑ s₂ ∈ W₂, ‖((N : ℝ) : ℂ) * A t₁ s₂‖ ^ (2 : ℕ))) := by
  have hNNN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hSumNN : 0 ≤ (∑ t₂ ∈ W₁, ‖A t₂ s₃‖ ^ (2 : ℕ)) +
      (∑ s₂ ∈ W₂.erase s₃, ‖A t₁ s₂‖ ^ (2 : ℕ)) :=
    add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hEraseLe : (∑ s₂ ∈ W₂.erase s₃, ‖A t₁ s₂‖ ^ (2 : ℕ)) ≤
      ∑ s₂ ∈ W₂, ‖A t₁ s₂‖ ^ (2 : ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset s₃ W₂) (fun _ _ _ => sq_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hSumNN]
  have hLe1 : (N : ℝ) ^ (3 : ℕ) *
      (‖A t₁ s₃‖ * ((∑ t₂ ∈ W₁, ‖A t₂ s₃‖ ^ (2 : ℕ)) +
        (∑ s₂ ∈ W₂.erase s₃, ‖A t₁ s₂‖ ^ (2 : ℕ)))) ≤
      (N : ℝ) ^ (3 : ℕ) *
      (‖A t₁ s₃‖ * ((∑ t₂ ∈ W₁, ‖A t₂ s₃‖ ^ (2 : ℕ)) +
        (∑ s₂ ∈ W₂, ‖A t₁ s₂‖ ^ (2 : ℕ)))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hEraseLe) (norm_nonneg _))
      (pow_nonneg hNNN 3)
  have hScaleId : (N : ℝ) ^ (3 : ℕ) *
      (‖A t₁ s₃‖ * ((∑ t₂ ∈ W₁, ‖A t₂ s₃‖ ^ (2 : ℕ)) +
        (∑ s₂ ∈ W₂, ‖A t₁ s₂‖ ^ (2 : ℕ)))) =
      ((N : ℝ) * ‖A t₁ s₃‖) *
        (((N : ℝ) ^ (2 : ℕ) * ∑ t₂ ∈ W₁, ‖A t₂ s₃‖ ^ (2 : ℕ)) +
          ((N : ℝ) ^ (2 : ℕ) * ∑ s₂ ∈ W₂, ‖A t₁ s₂‖ ^ (2 : ℕ))) := by ring
  have hNormN : ∀ x y : ℝ, ‖((N : ℝ) : ℂ) * A x y‖ = (N : ℝ) * ‖A x y‖ := by
    intro x y; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hNNN]
  have hSum1 : (N : ℝ) ^ (2 : ℕ) * ∑ t₂ ∈ W₁, ‖A t₂ s₃‖ ^ (2 : ℕ) =
      ∑ t₂ ∈ W₁, ‖((N : ℝ) : ℂ) * A t₂ s₃‖ ^ (2 : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t₂ _ => ?_)
    rw [hNormN t₂ s₃]; ring
  have hSum2 : (N : ℝ) ^ (2 : ℕ) * ∑ s₂ ∈ W₂, ‖A t₁ s₂‖ ^ (2 : ℕ) =
      ∑ s₂ ∈ W₂, ‖((N : ℝ) : ℂ) * A t₁ s₂‖ ^ (2 : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₂ _ => ?_)
    rw [hNormN t₁ s₂]; ring
  rw [hScaleId, ← hNormN t₁ s₃, hSum1, hSum2] at hLe1
  exact hLe1

private lemma target_pow_six_eq {N : ℕ} {D : ℝ} (W' : Finset ℝ)
    (hNPos : (0 : ℝ) < (N : ℝ)) (hDNN : 0 ≤ D) :
    (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) ^ (6 : ℕ) =
      (W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ) * (N : ℝ) ^ (6 / 5 : ℝ) := by
  have hW : (Real.sqrt (W'.card : ℝ)) ^ (6 : ℕ) = (W'.card : ℝ) ^ (3 : ℕ) := by
    calc (Real.sqrt (W'.card : ℝ)) ^ (6 : ℕ)
        = ((Real.sqrt (W'.card : ℝ)) ^ (2 : ℕ)) ^ (3 : ℕ) := by ring
      _ = (W'.card : ℝ) ^ (3 : ℕ) := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  have hD : (Real.sqrt D) ^ (6 : ℕ) = D ^ (3 : ℕ) := by
    calc (Real.sqrt D) ^ (6 : ℕ) = ((Real.sqrt D) ^ (2 : ℕ)) ^ (3 : ℕ) := by ring
      _ = D ^ (3 : ℕ) := by rw [Real.sq_sqrt hDNN]
  have hN : ((N : ℝ) ^ (1 / 5 : ℝ)) ^ (6 : ℕ) = (N : ℝ) ^ (6 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNPos.le]
    norm_num
  calc (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) ^ (6 : ℕ)
      = (Real.sqrt (W'.card : ℝ)) ^ (6 : ℕ) * (Real.sqrt D) ^ (6 : ℕ) *
          ((N : ℝ) ^ (1 / 5 : ℝ)) ^ (6 : ℕ) := by ring
    _ = (W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ) * (N : ℝ) ^ (6 / 5 : ℝ) := by rw [hW, hD, hN]

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N D C_LS W' W₁ W₂ A hN2 hLD hCLS hSub1 hSub2 hVdC hRow hCol
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hDPos : 0 < D := lt_of_lt_of_le (by positivity) hLD
  have hCard1 : (W₁.card : ℝ) ≤ (W'.card : ℝ) := by exact_mod_cast Finset.card_le_card hSub1
  have hCard2 : (W₂.card : ℝ) ≤ (W'.card : ℝ) := by exact_mod_cast Finset.card_le_card hSub2
  let D_entry : ℝ → ℝ → ℂ := fun t₁ s₃ =>
    A t₁ s₃ * (((∑ t₂ ∈ W₁, ‖A t₂ s₃‖ ^ (2 : ℕ)) +
      (∑ s₂ ∈ W₂.erase s₃, ‖A t₁ s₂‖ ^ (2 : ℕ)) : ℝ) : ℂ)
  let H_entry : ℝ → ℝ → ℂ := fun t₁ s₃ =>
    ∑ s₂ ∈ W₂.erase s₃, ∑ t₂ ∈ W₁.erase t₁, A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃
  -- 1. Pointwise split C = D_entry + H_entry
  have hSplitSum :
      (N : ℝ) ^ (6 : ℕ) *
        (∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂,
          ‖∑ s₂ ∈ W₂, ∑ t₂ ∈ W₁, A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃‖ ^ (2 : ℕ)) ≤
      (2 * ∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ)) +
      2 * (N : ℝ) ^ (6 : ℕ) * (∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ‖H_entry t₁ s₃‖ ^ (2 : ℕ)) := by
    have hPoint : ∀ t₁ ∈ W₁, ∀ s₃ ∈ W₂,
        (N : ℝ) ^ (6 : ℕ) *
          ‖∑ s₂ ∈ W₂, ∑ t₂ ∈ W₁, A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃‖ ^ (2 : ℕ) ≤
        2 * ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ) +
          2 * (N : ℝ) ^ (6 : ℕ) * ‖H_entry t₁ s₃‖ ^ (2 : ℕ) := by
      intro t₁ ht₁ s₃ hs₃
      rw [cubic_entry_split A ht₁ hs₃]
      have hTwo := norm_add_sq_le_two (D_entry t₁ s₃) (H_entry t₁ s₃)
      have hMul := mul_le_mul_of_nonneg_left hTwo (pow_nonneg hNPos.le 6)
      calc (N : ℝ) ^ (6 : ℕ) * ‖D_entry t₁ s₃ + H_entry t₁ s₃‖ ^ (2 : ℕ)
          ≤ (N : ℝ) ^ (6 : ℕ) * (2 * ‖D_entry t₁ s₃‖ ^ (2 : ℕ) + 2 * ‖H_entry t₁ s₃‖ ^ (2 : ℕ)) := hMul
        _ = 2 * ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ) +
              2 * (N : ℝ) ^ (6 : ℕ) * ‖H_entry t₁ s₃‖ ^ (2 : ℕ) := by ring
    calc (N : ℝ) ^ (6 : ℕ) * _
        = ∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂,
            (N : ℝ) ^ (6 : ℕ) *
              ‖∑ s₂ ∈ W₂, ∑ t₂ ∈ W₁, A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃‖ ^ (2 : ℕ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
      _ ≤ ∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂,
            (2 * ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ) +
              2 * (N : ℝ) ^ (6 : ℕ) * ‖H_entry t₁ s₃‖ ^ (2 : ℕ)) :=
            Finset.sum_le_sum (fun t₁ ht₁ => Finset.sum_le_sum (fun s₃ hs₃ => hPoint t₁ ht₁ s₃ hs₃))
      _ = (2 * ∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ)) +
            2 * (N : ℝ) ^ (6 : ℕ) * (∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ‖H_entry t₁ s₃‖ ^ (2 : ℕ)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- 2. Two-regime scissors at |W'| = N^(6/5)
  have hDegBound :
      2 * (∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ)) ≤
      ((1200 + 4 * C_LS) *
        (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))) ^ (6 : ℕ) := by
    have hTargetEq := target_pow_six_eq W' hNPos hDPos.le
    rcases le_or_gt (W'.card : ℝ) ((N : ℝ) ^ (6 / 5 : ℝ)) with hSmallW | hLargeW
    · -- Regime I: |W'| ≤ N^(6/5) via Van der Corput 400 √D
      have hPointD : ∀ t₁ ∈ W₁, ∀ s₃ ∈ W₂,
          ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ) ≤
            4 * (W'.card : ℝ) ^ (2 : ℕ) * (400 * Real.sqrt D) ^ (6 : ℕ) := by
        intro t₁ ht₁ s₃ hs₃
        have h1 := deg_norm_scaled_le N W₁ W₂ A t₁ s₃
        have hColBnd : ∑ t₂ ∈ W₁, ‖((N : ℝ) : ℂ) * A t₂ s₃‖ ^ (2 : ℕ) ≤
            (W'.card : ℝ) * (400 * Real.sqrt D) ^ (2 : ℕ) := by
          calc ∑ t₂ ∈ W₁, ‖((N : ℝ) : ℂ) * A t₂ s₃‖ ^ (2 : ℕ)
              ≤ ∑ _t₂ ∈ W₁, (400 * Real.sqrt D) ^ (2 : ℕ) :=
                Finset.sum_le_sum (fun t₂ ht₂ =>
                  pow_le_pow_left₀ (norm_nonneg _) (hVdC t₂ ht₂ s₃ hs₃) 2)
            _ = (W₁.card : ℝ) * (400 * Real.sqrt D) ^ (2 : ℕ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (W'.card : ℝ) * (400 * Real.sqrt D) ^ (2 : ℕ) :=
                mul_le_mul_of_nonneg_right hCard1 (by positivity)
        have hRowBnd : ∑ s₂ ∈ W₂, ‖((N : ℝ) : ℂ) * A t₁ s₂‖ ^ (2 : ℕ) ≤
            (W'.card : ℝ) * (400 * Real.sqrt D) ^ (2 : ℕ) := by
          calc ∑ s₂ ∈ W₂, ‖((N : ℝ) : ℂ) * A t₁ s₂‖ ^ (2 : ℕ)
              ≤ ∑ _s₂ ∈ W₂, (400 * Real.sqrt D) ^ (2 : ℕ) :=
                Finset.sum_le_sum (fun s₂ hs₂ =>
                  pow_le_pow_left₀ (norm_nonneg _) (hVdC t₁ ht₁ s₂ hs₂) 2)
            _ = (W₂.card : ℝ) * (400 * Real.sqrt D) ^ (2 : ℕ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (W'.card : ℝ) * (400 * Real.sqrt D) ^ (2 : ℕ) :=
                mul_le_mul_of_nonneg_right hCard2 (by positivity)
        have hProd : (N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖ ≤
            2 * (W'.card : ℝ) * (400 * Real.sqrt D) ^ (3 : ℕ) := by
          calc (N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖
              ≤ (400 * Real.sqrt D) *
                  (2 * ((W'.card : ℝ) * (400 * Real.sqrt D) ^ (2 : ℕ))) := by
                exact h1.trans (mul_le_mul (hVdC t₁ ht₁ s₃ hs₃)
                  (by linarith [hColBnd, hRowBnd])
                  (add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
                    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
                  (by positivity))
            _ = 2 * (W'.card : ℝ) * (400 * Real.sqrt D) ^ (3 : ℕ) := by ring
        calc ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ)
            ≤ (2 * (W'.card : ℝ) * (400 * Real.sqrt D) ^ (3 : ℕ)) ^ (2 : ℕ) :=
              pow_le_pow_left₀ (by positivity) hProd 2
          _ = 4 * (W'.card : ℝ) ^ (2 : ℕ) * (400 * Real.sqrt D) ^ (6 : ℕ) := by ring
      have hSumAll : 2 * (∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ)) ≤
          8 * (W'.card : ℝ) ^ (4 : ℕ) * (400 * Real.sqrt D) ^ (6 : ℕ) := by
        have h1 : (∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ)) ≤
            (W₁.card : ℝ) * ((W₂.card : ℝ) *
              (4 * (W'.card : ℝ) ^ (2 : ℕ) * (400 * Real.sqrt D) ^ (6 : ℕ))) := by
          calc _ ≤ ∑ _t₁ ∈ W₁, ∑ _s₃ ∈ W₂,
                  (4 * (W'.card : ℝ) ^ (2 : ℕ) * (400 * Real.sqrt D) ^ (6 : ℕ)) :=
                Finset.sum_le_sum (fun t₁ ht₁ => Finset.sum_le_sum (fun s₃ hs₃ => hPointD t₁ ht₁ s₃ hs₃))
            _ = (W₁.card : ℝ) * ((W₂.card : ℝ) *
                  (4 * (W'.card : ℝ) ^ (2 : ℕ) * (400 * Real.sqrt D) ^ (6 : ℕ))) := by
                simp [Finset.sum_const, nsmul_eq_mul]
        have hCardProd : (W₁.card : ℝ) * (W₂.card : ℝ) ≤ (W'.card : ℝ) ^ (2 : ℕ) := by
          rw [sq]; exact mul_le_mul hCard1 hCard2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc 2 * _ ≤ 2 * ((W₁.card : ℝ) * (W₂.card : ℝ) *
                (4 * (W'.card : ℝ) ^ (2 : ℕ) * (400 * Real.sqrt D) ^ (6 : ℕ))) := by linarith
          _ ≤ 2 * ((W'.card : ℝ) ^ (2 : ℕ) *
                (4 * (W'.card : ℝ) ^ (2 : ℕ) * (400 * Real.sqrt D) ^ (6 : ℕ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hCardProd (by positivity)) zero_le_two
          _ = 8 * (W'.card : ℝ) ^ (4 : ℕ) * (400 * Real.sqrt D) ^ (6 : ℕ) := by ring
      have hSqrtD6 : (400 * Real.sqrt D) ^ (6 : ℕ) = (400 : ℝ) ^ (6 : ℕ) * D ^ (3 : ℕ) := by
        calc (400 * Real.sqrt D) ^ (6 : ℕ)
            = (400 : ℝ) ^ (6 : ℕ) * ((Real.sqrt D) ^ (2 : ℕ)) ^ (3 : ℕ) := by ring
          _ = (400 : ℝ) ^ (6 : ℕ) * D ^ (3 : ℕ) := by rw [Real.sq_sqrt hDPos.le]
      have hW4Le : (W'.card : ℝ) ^ (4 : ℕ) * D ^ (3 : ℕ) ≤
          (W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ) * (N : ℝ) ^ (6 / 5 : ℝ) := by
        have hMul := mul_le_mul_of_nonneg_left hSmallW
          (show 0 ≤ (W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ) by positivity)
        linarith [show ((W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ)) * (W'.card : ℝ) =
          (W'.card : ℝ) ^ (4 : ℕ) * D ^ (3 : ℕ) by ring]
      have h1200Le : (1200 : ℝ) ^ (6 : ℕ) ≤ (1200 + 4 * C_LS) ^ (6 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 6
      calc 2 * _ ≤ 8 * (W'.card : ℝ) ^ (4 : ℕ) * ((400 : ℝ) ^ (6 : ℕ) * D ^ (3 : ℕ)) := by
              rwa [hSqrtD6] at hSumAll
        _ = (8 * (400 : ℝ) ^ (6 : ℕ)) * ((W'.card : ℝ) ^ (4 : ℕ) * D ^ (3 : ℕ)) := by ring
        _ ≤ (1200 : ℝ) ^ (6 : ℕ) * ((W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ) * (N : ℝ) ^ (6 / 5 : ℝ)) :=
            mul_le_mul (by norm_num) hW4Le (by positivity) (by norm_num)
        _ ≤ (1200 + 4 * C_LS) ^ (6 : ℕ) *
              ((Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) ^ (6 : ℕ)) := by
            rw [← hTargetEq]
            exact mul_le_mul_of_nonneg_right h1200Le (by positivity)
        _ = ((1200 + 4 * C_LS) *
              (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))) ^ (6 : ℕ) := by
            ring
    · -- Regime II: N^(6/5) < |W'| via Row/Col Large Sieve
      have hPointD : ∀ t₁ ∈ W₁, ∀ s₃ ∈ W₂,
          ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ) ≤
            4 * C_LS ^ (2 : ℕ) * (N : ℝ) ^ (2 : ℕ) * D ^ (2 : ℕ) *
              ‖((N : ℝ) : ℂ) * A t₁ s₃‖ ^ (2 : ℕ) := by
        intro t₁ ht₁ s₃ hs₃
        have h1 := deg_norm_scaled_le N W₁ W₂ A t₁ s₃
        have hSumRC : (∑ t₂ ∈ W₁, ‖((N : ℝ) : ℂ) * A t₂ s₃‖ ^ (2 : ℕ)) +
            (∑ s₂ ∈ W₂, ‖((N : ℝ) : ℂ) * A t₁ s₂‖ ^ (2 : ℕ)) ≤
            2 * C_LS * (N : ℝ) * D := by
          linarith [hCol s₃ hs₃, hRow t₁ ht₁]
        have hProd : (N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖ ≤
            ‖((N : ℝ) : ℂ) * A t₁ s₃‖ * (2 * C_LS * (N : ℝ) * D) :=
          h1.trans (mul_le_mul_of_nonneg_left hSumRC (norm_nonneg _))
        calc ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ)
            ≤ (‖((N : ℝ) : ℂ) * A t₁ s₃‖ * (2 * C_LS * (N : ℝ) * D)) ^ (2 : ℕ) :=
              pow_le_pow_left₀ (by positivity) hProd 2
          _ = 4 * C_LS ^ (2 : ℕ) * (N : ℝ) ^ (2 : ℕ) * D ^ (2 : ℕ) *
                ‖((N : ℝ) : ℂ) * A t₁ s₃‖ ^ (2 : ℕ) := by ring
      have hSumAll : 2 * (∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ)) ≤
          8 * C_LS ^ (3 : ℕ) * ((W'.card : ℝ) * (N : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ)) := by
        have h1 : (∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ)) ≤
            ∑ t₁ ∈ W₁, (4 * C_LS ^ (2 : ℕ) * (N : ℝ) ^ (2 : ℕ) * D ^ (2 : ℕ)) *
              (C_LS * (N : ℝ) * D) := by
          refine Finset.sum_le_sum (fun t₁ ht₁ => ?_)
          calc ∑ s₃ ∈ W₂, ((N : ℝ) ^ (3 : ℕ) * ‖D_entry t₁ s₃‖) ^ (2 : ℕ)
              ≤ ∑ s₃ ∈ W₂, (4 * C_LS ^ (2 : ℕ) * (N : ℝ) ^ (2 : ℕ) * D ^ (2 : ℕ)) *
                  ‖((N : ℝ) : ℂ) * A t₁ s₃‖ ^ (2 : ℕ) :=
                Finset.sum_le_sum (fun s₃ hs₃ => hPointD t₁ ht₁ s₃ hs₃)
            _ = (4 * C_LS ^ (2 : ℕ) * (N : ℝ) ^ (2 : ℕ) * D ^ (2 : ℕ)) *
                  ∑ s₃ ∈ W₂, ‖((N : ℝ) : ℂ) * A t₁ s₃‖ ^ (2 : ℕ) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (4 * C_LS ^ (2 : ℕ) * (N : ℝ) ^ (2 : ℕ) * D ^ (2 : ℕ)) *
                  (C_LS * (N : ℝ) * D) :=
                mul_le_mul_of_nonneg_left (hRow t₁ ht₁) (by positivity)
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have h2 := le_trans h1
          (mul_le_mul_of_nonneg_right hCard1 (by positivity))
        calc 2 * _ ≤ 2 * ((W'.card : ℝ) * ((4 * C_LS ^ (2 : ℕ) * (N : ℝ) ^ (2 : ℕ) * D ^ (2 : ℕ)) *
                (C_LS * (N : ℝ) * D))) := mul_le_mul_of_nonneg_left h2 zero_le_two
          _ = 8 * C_LS ^ (3 : ℕ) * ((W'.card : ℝ) * (N : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ)) := by ring
      -- Show |W'| * N^3 * D^3 ≤ |W'|^3 * D^3 * N^(6/5) since N^(9/5) ≤ N^(12/5) < |W'|^2
      have hN3Split : (N : ℝ) ^ (3 : ℕ) = (N : ℝ) ^ (9 / 5 : ℝ) * (N : ℝ) ^ (6 / 5 : ℝ) := by
        rw [← Real.rpow_add hNPos, show (9 / 5 : ℝ) + 6 / 5 = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have hN95LeW2 : (N : ℝ) ^ (9 / 5 : ℝ) ≤ (W'.card : ℝ) ^ (2 : ℕ) := by
        have hExp : (N : ℝ) ^ (9 / 5 : ℝ) ≤ (N : ℝ) ^ (12 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
        have hSqPow : ((N : ℝ) ^ (6 / 5 : ℝ)) ^ (2 : ℕ) = (N : ℝ) ^ (12 / 5 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNPos.le]; norm_num
        rw [← hSqPow] at hExp
        exact hExp.trans (pow_le_pow_left₀ (by positivity) hLargeW.le 2)
      have hWN3Le : (W'.card : ℝ) * (N : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ) ≤
          (W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ) * (N : ℝ) ^ (6 / 5 : ℝ) := by
        rw [hN3Split]
        have hMul := mul_le_mul_of_nonneg_right hN95LeW2
          (show 0 ≤ (W'.card : ℝ) * D ^ (3 : ℕ) * (N : ℝ) ^ (6 / 5 : ℝ) by positivity)
        linarith [show (N : ℝ) ^ (9 / 5 : ℝ) * ((W'.card : ℝ) * D ^ (3 : ℕ) * (N : ℝ) ^ (6 / 5 : ℝ)) =
            (W'.card : ℝ) * ((N : ℝ) ^ (9 / 5 : ℝ) * (N : ℝ) ^ (6 / 5 : ℝ)) * D ^ (3 : ℕ) by ring,
          show (W'.card : ℝ) ^ (2 : ℕ) * ((W'.card : ℝ) * D ^ (3 : ℕ) * (N : ℝ) ^ (6 / 5 : ℝ)) =
            (W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ) * (N : ℝ) ^ (6 / 5 : ℝ) by ring]
      have hCoeffLe : 8 * C_LS ^ (3 : ℕ) ≤ (1200 + 4 * C_LS) ^ (6 : ℕ) := by
        have hC3Le6 : C_LS ^ (3 : ℕ) ≤ C_LS ^ (6 : ℕ) := by
          have hC3 : 1 ≤ C_LS ^ (3 : ℕ) := one_le_pow₀ hCLS
          nlinarith
        have h4C : (4 * C_LS) ^ (6 : ℕ) ≤ (1200 + 4 * C_LS) ^ (6 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (by linarith) 6
        have hEq4 : (4 * C_LS) ^ (6 : ℕ) = 4096 * C_LS ^ (6 : ℕ) := by ring
        linarith [show 0 ≤ C_LS ^ (6 : ℕ) by positivity]
      calc 2 * _ ≤ 8 * C_LS ^ (3 : ℕ) * ((W'.card : ℝ) * (N : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ)) := hSumAll
        _ ≤ (1200 + 4 * C_LS) ^ (6 : ℕ) *
              ((W'.card : ℝ) ^ (3 : ℕ) * D ^ (3 : ℕ) * (N : ℝ) ^ (6 / 5 : ℝ)) :=
            mul_le_mul hCoeffLe hWN3Le (by positivity) (by positivity)
        _ = ((1200 + 4 * C_LS) *
              (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))) ^ (6 : ℕ) := by
            rw [← hTargetEq]; ring
  linarith [hSplitSum, hDegBound]
