import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Boundary-Free Abel Summation & Compressed-Regime Cubic Closure

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`:
1. Establishes the general discrete summation-by-parts telescoping formula on `Finset.Ico a b`
   by induction on `b`, cancelling both boundary terms `W b * S b - W a * S a = 0` when
   `W a = W b = 0`.
2. In the compressed regime `T ≤ (π / 2) N`, shows every pair `(t₁, t₂) ∈ W × W` (`W ⊆ [0, T]`)
   satisfies `|t₂ - t₁| ≤ T ≤ (π / 2) N`, extinguishing the super-Nyquist sum identically (`= 0`),
   and extracts the cube root of `|W|³ V⁶ ≤ 4 C_diag C_op N⁶` to obtain
   `|W| ≤ (4 C_diag C_op + 1) N² V⁻²`.
-/

open Complex Finset
open scoped BigOperators

private lemma sum_Ico_abel_general (a : ℕ) (W S : ℕ → ℂ) :
    ∀ b : ℕ, a ≤ b →
      (∑ n ∈ Finset.Ico a b, W n * (S (n + 1) - S n)) =
        W b * S b - W a * S a - ∑ n ∈ Finset.Ico a b, (W (n + 1) - W n) * S (n + 1) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, Finset.sum_Ico_succ_top hak, ih]
    ring

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro a b W S hab hWa hWb
    rw [sum_Ico_abel_general a W S b hab, hWa, hWb]
    ring
  · intro N V T C_diag C_op W h K_sm hNPos hVPos hCDiag hCop hComp hBase hOp hIneq
    have hNPosR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNPos
    have hOffZero :
        (∑ t₁ ∈ W, ∑ t₂ ∈ W,
          (star (h t₁) * h t₂ *
            (if (Real.pi / 2) * (N : ℝ) < |t₂ - t₁| then K_sm t₁ t₂ else 0)).re) = 0 := by
      apply Finset.sum_eq_zero
      intro t₁ ht₁
      apply Finset.sum_eq_zero
      intro t₂ ht₂
      obtain ⟨h10, h1T⟩ := hBase t₁ ht₁
      obtain ⟨h20, h2T⟩ := hBase t₂ ht₂
      have hAbsLeT : |t₂ - t₁| ≤ T := by
        rw [abs_le]
        constructor <;> linarith
      have hNotGt : ¬ (Real.pi / 2) * (N : ℝ) < |t₂ - t₁| :=
        not_lt.mpr (hAbsLeT.trans hComp)
      simp [hNotGt]
    rw [hOffZero, add_zero] at hIneq
    have hDenPos : 0 < 4 * (N : ℝ) ^ (3 : ℕ) := by positivity
    have hCubLe1 : (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) ≤
        4 * C_diag * C_op * (N : ℝ) ^ (6 : ℕ) := by
      have hStep1 := (div_le_iff₀ hDenPos).mp hIneq
      have hStep2 : C_diag * (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) * (4 * (N : ℝ) ^ (3 : ℕ)) ≤
          4 * C_diag * C_op * (N : ℝ) ^ (6 : ℕ) := by
        have hMul := mul_le_mul_of_nonneg_left hOp (by positivity : 0 ≤ C_diag * (N : ℝ))
        have hMul2 := mul_le_mul_of_nonneg_right hMul hDenPos.le
        calc
          C_diag * (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) * (4 * (N : ℝ) ^ (3 : ℕ))
            ≤ C_diag * (N : ℝ) * (C_op * (N : ℝ) ^ (2 : ℕ)) * (4 * (N : ℝ) ^ (3 : ℕ)) := hMul2
          _ = 4 * C_diag * C_op * (N : ℝ) ^ (6 : ℕ) := by ring
      exact hStep1.trans hStep2
    let A : ℝ := 4 * C_diag * C_op + 1
    have hAGe1 : 1 ≤ A := by dsimp [A]; linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hCDiag) hCop]
    have hAPos : 0 < A := lt_of_lt_of_le zero_lt_one hAGe1
    have hA3 : 4 * C_diag * C_op ≤ A ^ (3 : ℕ) := by
      have h1 : 4 * C_diag * C_op ≤ A := by dsimp [A]; linarith
      exact h1.trans (by simpa using pow_le_pow_right₀ hAGe1 (by norm_num : 1 ≤ 3))
    have hCubLe2 : ((W.card : ℝ) * V ^ (2 : ℕ)) ^ (3 : ℕ) ≤
        (A * (N : ℝ) ^ (2 : ℕ)) ^ (3 : ℕ) := by
      calc
        ((W.card : ℝ) * V ^ (2 : ℕ)) ^ (3 : ℕ)
          = (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) := by ring
        _ ≤ 4 * C_diag * C_op * (N : ℝ) ^ (6 : ℕ) := hCubLe1
        _ ≤ A ^ (3 : ℕ) * (N : ℝ) ^ (6 : ℕ) :=
            mul_le_mul_of_nonneg_right hA3 (by positivity)
        _ = (A * (N : ℝ) ^ (2 : ℕ)) ^ (3 : ℕ) := by ring
    have hLinLe : (W.card : ℝ) * V ^ (2 : ℕ) ≤ A * (N : ℝ) ^ (2 : ℕ) :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp hCubLe2
    have hVNeg2 : V ^ (-2 : ℝ) = 1 / V ^ (2 : ℕ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hVPos.le,
        Real.rpow_natCast, one_div]
    rw [hVNeg2]
    have hV2Pos : 0 < V ^ (2 : ℕ) := pow_pos hVPos 2
    calc
      (W.card : ℝ)
        = ((W.card : ℝ) * V ^ (2 : ℕ)) * (1 / V ^ (2 : ℕ)) := by
            field_simp [hV2Pos.ne']
      _ ≤ (A * (N : ℝ) ^ (2 : ℕ)) * (1 / V ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_right hLinLe (by positivity)
