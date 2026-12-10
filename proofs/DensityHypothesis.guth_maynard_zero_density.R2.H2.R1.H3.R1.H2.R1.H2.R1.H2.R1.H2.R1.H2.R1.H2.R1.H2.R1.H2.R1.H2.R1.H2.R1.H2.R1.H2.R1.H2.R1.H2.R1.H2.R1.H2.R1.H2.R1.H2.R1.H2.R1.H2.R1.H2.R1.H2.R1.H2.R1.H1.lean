import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Bipartite Cubic Schatten-6 (`Tr((A^* A)^3)`) Operator Amplification

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`) via a four-stage finite Cauchy–Schwarz cascade eliminating
`v₁` and `v₂` without spectral decomposition overhead.
-/

open Complex Finset
open scoped BigOperators

private lemma norm_sq_eq_star_mul_re (z : ℂ) :
    ‖z‖ ^ (2 : ℕ) = (star z * z).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma cs_inner_sq_le {W : Finset ℝ} (f g : ℝ → ℂ) {S : ℝ}
    (hSNN : 0 ≤ S) (hSEq : S = ∑ x ∈ W, (star (f x) * g x).re) :
    S ^ (2 : ℕ) ≤ (∑ x ∈ W, ‖f x‖ ^ (2 : ℕ)) * (∑ x ∈ W, ‖g x‖ ^ (2 : ℕ)) := by
  have hSLe : S ≤ ∑ x ∈ W, ‖f x‖ * ‖g x‖ := by
    rw [hSEq]
    refine Finset.sum_le_sum (fun x _ => ?_)
    calc (star (f x) * g x).re ≤ ‖star (f x) * g x‖ := Complex.re_le_norm _
      _ = ‖f x‖ * ‖g x‖ := by rw [norm_mul, norm_star]
  have hSq1 : S ^ (2 : ℕ) ≤ (∑ x ∈ W, ‖f x‖ * ‖g x‖) ^ (2 : ℕ) :=
    pow_le_pow_left₀ hSNN hSLe 2
  exact hSq1.trans (Finset.sum_mul_sq_le_sq_mul_sq W (fun x => ‖f x‖) (fun x => ‖g x‖))

private lemma pow_six_le_imp_le {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hPow : a ^ (6 : ℕ) ≤ b ^ (6 : ℕ)) : a ≤ b := by
  by_contra hNot
  have hLt : b < a := lt_of_not_ge hNot
  have hPowLt : b ^ (6 : ℕ) < a ^ (6 : ℕ) := pow_lt_pow_left₀ hLt hb (by norm_num)
  linarith

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N Λ W₁ W₂ A v₁ v₂ hΛNN hv1 hv2 hFrob6
  let y₁ : ℝ → ℂ := fun t₁ => ∑ s ∈ W₂, A t₁ s * v₂ s
  let z₁ : ℝ → ℂ := fun s => ∑ t₁ ∈ W₁, star (A t₁ s) * y₁ t₁
  let y₂ : ℝ → ℂ := fun t₁ => ∑ s ∈ W₂, A t₁ s * z₁ s
  let C : ℝ → ℝ → ℂ := fun t₁ s₃ =>
    ∑ s₂ ∈ W₂, ∑ t₂ ∈ W₁, A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃
  let S : ℝ := ∑ t₁ ∈ W₁, ∑ t₂ ∈ W₂, (star (v₁ t₁) * v₂ t₂ * A t₁ t₂).re
  let E₁ : ℝ := ∑ t₁ ∈ W₁, ‖y₁ t₁‖ ^ (2 : ℕ)
  let E₂ : ℝ := ∑ s ∈ W₂, ‖z₁ s‖ ^ (2 : ℕ)
  let E₃ : ℝ := ∑ t₁ ∈ W₁, ‖y₂ t₁‖ ^ (2 : ℕ)
  have hE1NN : 0 ≤ E₁ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hE2NN : 0 ≤ E₂ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hE3NN : 0 ≤ E₃ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change (N : ℝ) * S ≤ Λ
  by_cases hNSLe0 : (N : ℝ) * S ≤ 0
  · exact le_trans hNSLe0 hΛNN
  · have hNSPos : 0 < (N : ℝ) * S := lt_of_not_ge hNSLe0
    have hNPos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hSPos : 0 < S := by
      by_contra hSLe0
      have hProdLe0 : (N : ℝ) * S ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hNPos (not_lt.mp hSLe0)
      linarith
    -- Step 1: S^2 ≤ E₁
    have hSEq : S = ∑ t₁ ∈ W₁, (star (v₁ t₁) * y₁ t₁).re := by
      dsimp only [S, y₁]
      refine Finset.sum_congr rfl (fun t₁ _ => ?_)
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl (fun t₂ _ => ?_)
      congr 1; ring
    have hStep1 : S ^ (2 : ℕ) ≤ E₁ := by
      have hCS := cs_inner_sq_le v₁ y₁ hSPos.le hSEq
      exact hCS.trans (mul_le_of_le_one_left hE1NN hv1)
    -- Step 2: E₁^2 ≤ E₂
    have hStarZ1 : ∀ s : ℝ, star (z₁ s) = ∑ t₁ ∈ W₁, star (y₁ t₁) * A t₁ s := by
      intro s
      dsimp only [z₁]
      rw [star_sum]
      refine Finset.sum_congr rfl (fun t₁ _ => ?_)
      rw [star_mul, star_star, mul_comm]
    have hE1Eq : E₁ = ∑ s ∈ W₂, (star (z₁ s) * v₂ s).re := by
      dsimp only [E₁]
      have h1 : (∑ t₁ ∈ W₁, ‖y₁ t₁‖ ^ (2 : ℕ)) =
          ∑ t₁ ∈ W₁, ∑ s ∈ W₂, (star (y₁ t₁) * A t₁ s * v₂ s).re := by
        refine Finset.sum_congr rfl (fun t₁ _ => ?_)
        rw [norm_sq_eq_star_mul_re (y₁ t₁)]
        dsimp only [y₁]
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        congr 1; ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [hStarZ1 s, Finset.sum_mul, Complex.re_sum]
    have hStep2 : E₁ ^ (2 : ℕ) ≤ E₂ := by
      have hCS := cs_inner_sq_le z₁ v₂ hE1NN hE1Eq
      exact hCS.trans (mul_le_of_le_one_right hE2NN hv2)
    -- Step 3: E₂^2 ≤ E₁ * E₃, hence E₁^3 ≤ E₃
    have hE2Eq : E₂ = ∑ t₁ ∈ W₁, (star (y₁ t₁) * y₂ t₁).re := by
      dsimp only [E₂]
      have h1 : (∑ s ∈ W₂, ‖z₁ s‖ ^ (2 : ℕ)) =
          ∑ s ∈ W₂, ∑ t₁ ∈ W₁, (star (y₁ t₁) * (A t₁ s * z₁ s)).re := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [norm_sq_eq_star_mul_re (z₁ s), hStarZ1 s, Finset.sum_mul, Complex.re_sum]
        refine Finset.sum_congr rfl (fun t₁ _ => ?_)
        congr 1; ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t₁ _ => ?_)
      dsimp only [y₂]
      rw [Finset.mul_sum, Complex.re_sum]
    have hStep3CS : E₂ ^ (2 : ℕ) ≤ E₁ * E₃ := cs_inner_sq_le y₁ y₂ hE2NN hE2Eq
    have hE1Cube : E₁ ^ (3 : ℕ) ≤ E₃ := by
      have hE1Pos : 0 < E₁ := lt_of_lt_of_le (pow_pos hSPos 2) hStep1
      have hE1Pow4 : E₁ * E₁ ^ (3 : ℕ) ≤ E₁ * E₃ := by
        have hSq := pow_le_pow_left₀ (sq_nonneg E₁) hStep2 2
        calc E₁ * E₁ ^ (3 : ℕ) = (E₁ ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
          _ ≤ E₂ ^ (2 : ℕ) := hSq
          _ ≤ E₁ * E₃ := hStep3CS
      exact le_of_mul_le_mul_left hE1Pow4 hE1Pos
    -- Step 4: E₃ ≤ ∑_{t₁ ∈ W₁} ∑_{s₃ ∈ W₂} ‖C t₁ s₃‖²
    have hy2Eq : ∀ t₁ : ℝ, y₂ t₁ = ∑ s₃ ∈ W₂, C t₁ s₃ * v₂ s₃ := by
      intro t₁
      dsimp only [y₂, z₁, y₁, C]
      have hExpand :
          (∑ s₂ ∈ W₂, A t₁ s₂ * ∑ t₂ ∈ W₁, star (A t₂ s₂) * ∑ s₃ ∈ W₂, A t₂ s₃ * v₂ s₃) =
          ∑ s₂ ∈ W₂, ∑ t₂ ∈ W₁, ∑ s₃ ∈ W₂, (A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃) * v₂ s₃ := by
        refine Finset.sum_congr rfl (fun s₂ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t₂ _ => ?_)
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s₃ _ => ?_)
        ring
      rw [hExpand]
      have hComm1 :
          (∑ s₂ ∈ W₂, (∑ t₂ ∈ W₁, ∑ s₃ ∈ W₂, (A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃) * v₂ s₃ : ℂ)) =
          ∑ s₂ ∈ W₂, (∑ s₃ ∈ W₂, ∑ t₂ ∈ W₁, (A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃) * v₂ s₃ : ℂ) := by
        refine Finset.sum_congr rfl (fun s₂ _ => ?_)
        exact Finset.sum_comm
      have hComm2 :
          (∑ s₂ ∈ W₂, (∑ s₃ ∈ W₂, ∑ t₂ ∈ W₁, (A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃) * v₂ s₃ : ℂ)) =
          ∑ s₃ ∈ W₂, ∑ s₂ ∈ W₂, ∑ t₂ ∈ W₁, (A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃) * v₂ s₃ := by
        exact Finset.sum_comm
      rw [hComm1, hComm2]
      refine Finset.sum_congr rfl (fun s₃ _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun s₂ _ => ?_)
      rw [Finset.sum_mul]
    have hStep4 : E₃ ≤ ∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ‖C t₁ s₃‖ ^ (2 : ℕ) := by
      dsimp only [E₃]
      refine Finset.sum_le_sum (fun t₁ _ => ?_)
      have hNormLe : ‖y₂ t₁‖ ≤ ∑ s₃ ∈ W₂, ‖C t₁ s₃‖ * ‖v₂ s₃‖ := by
        rw [hy2Eq t₁]
        calc ‖∑ s₃ ∈ W₂, C t₁ s₃ * v₂ s₃‖
            ≤ ∑ s₃ ∈ W₂, ‖C t₁ s₃ * v₂ s₃‖ := norm_sum_le _ _
          _ = ∑ s₃ ∈ W₂, ‖C t₁ s₃‖ * ‖v₂ s₃‖ :=
              Finset.sum_congr rfl (fun _ _ => norm_mul _ _)
      have hSq := (pow_le_pow_left₀ (norm_nonneg _) hNormLe 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq W₂ (fun s₃ => ‖C t₁ s₃‖) (fun s₃ => ‖v₂ s₃‖))
      exact hSq.trans (mul_le_of_le_one_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hv2)
    -- Final combination: ((N : ℝ) * S)^6 ≤ Λ^6
    have hS6 : S ^ (6 : ℕ) ≤ ∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ‖C t₁ s₃‖ ^ (2 : ℕ) := by
      calc S ^ (6 : ℕ) = (S ^ (2 : ℕ)) ^ (3 : ℕ) := by ring
        _ ≤ E₁ ^ (3 : ℕ) := pow_le_pow_left₀ (sq_nonneg S) hStep1 3
        _ ≤ E₃ := hE1Cube
        _ ≤ ∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ‖C t₁ s₃‖ ^ (2 : ℕ) := hStep4
    have hNS6 : ((N : ℝ) * S) ^ (6 : ℕ) ≤ Λ ^ (6 : ℕ) := by
      calc ((N : ℝ) * S) ^ (6 : ℕ) = (N : ℝ) ^ (6 : ℕ) * S ^ (6 : ℕ) := mul_pow _ _ 6
        _ ≤ (N : ℝ) ^ (6 : ℕ) * (∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ‖C t₁ s₃‖ ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_left hS6 (pow_nonneg hNPos 6)
        _ ≤ Λ ^ (6 : ℕ) := hFrob6
    exact pow_six_le_imp_le hNSPos.le hΛNN hNS6
