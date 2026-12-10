import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Complete Sub-Nyquist Smooth Kernel Closure (`C_med = 1700000`)

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.
-/

open Finset
open scoped BigOperators

private lemma norm_nat_cpow_mul_I {n : ℕ} (hn : 0 < n) (Δ : ℝ) :
    ‖(n : ℂ) ^ ((Δ : ℂ) * Complex.I)‖ = 1 := by
  have hnPosR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnNe : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnNe, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hnPosR.le, Complex.norm_exp]
  have hEq : (Real.log (n : ℝ) : ℂ) * ((Δ : ℂ) * Complex.I) =
      ((Real.log (n : ℝ) * Δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hEq, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

private lemma cpow_succ_sub_eq {n : ℕ} (hn : 0 < n) (Δ : ℝ) :
    ((n + 1 : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I) - (n : ℂ) ^ ((Δ : ℂ) * Complex.I) =
      (n : ℂ) ^ ((Δ : ℂ) * Complex.I) *
        (Complex.exp (((Δ * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I) - 1) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1Pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hnNeC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn1NeC : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_pos n).ne'
  rw [mul_sub, mul_one]
  congr 1
  rw [Complex.cpow_def_of_ne_zero hn1NeC, Complex.cpow_def_of_ne_zero hnNeC,
    ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hn1Pos.le, ← Complex.ofReal_log hnPos.le, ← Complex.exp_add]
  congr 1
  have hL : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) =
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
    Real.log_div hn1Pos.ne' hnPos.ne'
  rw [hL]
  push_cast
  ring

private lemma log_step_bounds {N n : ℕ} (hN : 1 ≤ N) (h2n : N ≤ 2 * n) :
    0 ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ∧
    Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 2 / (N : ℝ) := by
  have hnNat : 0 < n := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnNat
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hEq1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
    push_cast; rw [add_div, div_self hnPos.ne']
  have hGe1 : 1 ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [hEq1]; linarith [one_div_pos.mpr hnPos]
  refine ⟨Real.log_nonneg hGe1, ?_⟩
  rw [hEq1]
  have hExp : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (n : ℝ))]
  have hPos1 : 0 < 1 + 1 / (n : ℝ) := by positivity
  have hLogLe : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    have hMono := Real.log_le_log hPos1 hExp
    rwa [Real.log_exp] at hMono
  have hCast : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h2n
  have h1nLe2N : 1 / (n : ℝ) ≤ 2 / (N : ℝ) := by
    rw [div_le_div_iff₀ hnPos hNPos]; linarith
  exact hLogLe.trans h1nLe2N

private lemma norm_exp_mul_I (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

private lemma exp_sub_exp_norm_eq (α β : ℝ) :
    ‖(Complex.exp ((α : ℂ) * Complex.I) - 1) - (Complex.exp ((β : ℂ) * Complex.I) - 1)‖ =
      ‖Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) - 1‖ := by
  have e1 : Complex.exp ((β : ℂ) * Complex.I) * Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((α : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hId : (Complex.exp ((α : ℂ) * Complex.I) - 1) - (Complex.exp ((β : ℂ) * Complex.I) - 1) =
      Complex.exp ((β : ℂ) * Complex.I) *
        (Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) - 1) := by
    linear_combination -e1
  rw [hId, norm_mul, norm_exp_mul_I, one_mul]

private lemma exp_second_diff_norm_eq (θ₀ θ₁ θ₂ : ℝ) :
    ‖(Complex.exp ((θ₂ : ℂ) * Complex.I) - 1) -
        2 * (Complex.exp ((θ₁ : ℂ) * Complex.I) - 1) +
        (Complex.exp ((θ₀ : ℂ) * Complex.I) - 1)‖ =
      ‖(Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) - 1) +
        (Complex.exp (((-(θ₁ - θ₀) : ℝ) : ℂ) * Complex.I) - 1)‖ := by
  have e1 : Complex.exp ((θ₁ : ℂ) * Complex.I) *
      Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : Complex.exp ((θ₁ : ℂ) * Complex.I) *
      Complex.exp (((-(θ₁ - θ₀) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ₀ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hId :
      (Complex.exp ((θ₂ : ℂ) * Complex.I) - 1) -
        2 * (Complex.exp ((θ₁ : ℂ) * Complex.I) - 1) +
        (Complex.exp ((θ₀ : ℂ) * Complex.I) - 1) =
      Complex.exp ((θ₁ : ℂ) * Complex.I) *
        ((Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) - 1) +
          (Complex.exp (((-(θ₁ - θ₀) : ℝ) : ℂ) * Complex.I) - 1)) := by
    linear_combination -e1 - e2
  rw [hId, norm_mul, norm_exp_mul_I, one_mul]

private lemma inv_sub_inv_bound {r₀ r₁ : ℂ} {B D : ℝ}
    (hr₀ : r₀ ≠ 0) (hr₁ : r₁ ≠ 0)
    (hq₀ : ‖r₀⁻¹‖ ≤ B) (hq₁ : ‖r₁⁻¹‖ ≤ B) (hd : ‖r₁ - r₀‖ ≤ D) (hB : 0 ≤ B) :
    ‖r₁⁻¹ - r₀⁻¹‖ ≤ D * B * B := by
  have hId : r₁⁻¹ - r₀⁻¹ = -(r₁ - r₀) * r₁⁻¹ * r₀⁻¹ := by
    field_simp [hr₀, hr₁]
    ring
  rw [hId, norm_mul, norm_mul, norm_neg]
  have h1 : ‖r₁ - r₀‖ * ‖r₁⁻¹‖ ≤ D * B :=
    mul_le_mul hd hq₁ (norm_nonneg _) (le_trans (norm_nonneg _) hd)
  exact mul_le_mul h1 hq₀ (norm_nonneg _) (mul_nonneg (le_trans (norm_nonneg _) hd) hB)

private lemma inv_second_diff_bound {r₀ r₁ r₂ : ℂ} {B R₁ D₁ D₂ : ℝ}
    (hr₀ : r₀ ≠ 0) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hq₀ : ‖r₀⁻¹‖ ≤ B) (hq₁ : ‖r₁⁻¹‖ ≤ B) (hq₂ : ‖r₂⁻¹‖ ≤ B)
    (hR₁ : ‖r₁‖ ≤ R₁) (hd₀ : ‖r₁ - r₀‖ ≤ D₁) (hd₁ : ‖r₂ - r₁‖ ≤ D₁)
    (hdd : ‖r₂ - 2 * r₁ + r₀‖ ≤ D₂) (hB : 0 ≤ B) :
    ‖r₂⁻¹ - 2 * r₁⁻¹ + r₀⁻¹‖ ≤ (R₁ * D₂ + 2 * D₁ * D₁) * (B * B * B) := by
  have hId : r₂⁻¹ - 2 * r₁⁻¹ + r₀⁻¹ =
      (-r₁ * (r₂ - 2 * r₁ + r₀) + 2 * (r₂ - r₁) * (r₁ - r₀)) * (r₀⁻¹ * r₁⁻¹ * r₂⁻¹) := by
    field_simp [hr₀, hr₁, hr₂]
    ring
  have hR₁NN : 0 ≤ R₁ := le_trans (norm_nonneg _) hR₁
  have hD₁NN : 0 ≤ D₁ := le_trans (norm_nonneg _) hd₀
  have hNum : ‖-r₁ * (r₂ - 2 * r₁ + r₀) + 2 * (r₂ - r₁) * (r₁ - r₀)‖ ≤ R₁ * D₂ + 2 * D₁ * D₁ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_neg]
      exact mul_le_mul hR₁ hdd (norm_nonneg _) hR₁NN
    · rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have hProd : ‖r₂ - r₁‖ * ‖r₁ - r₀‖ ≤ D₁ * D₁ :=
        mul_le_mul hd₁ hd₀ (norm_nonneg _) hD₁NN
      linarith
  have hDen12 : ‖r₀⁻¹ * r₁⁻¹‖ ≤ B * B := by
    rw [norm_mul]
    exact mul_le_mul hq₀ hq₁ (norm_nonneg _) hB
  have hDen123 : ‖r₀⁻¹ * r₁⁻¹ * r₂⁻¹‖ ≤ B * B * B := by
    rw [norm_mul]
    exact mul_le_mul hDen12 hq₂ (norm_nonneg _) (mul_nonneg hB hB)
  rw [hId, norm_mul]
  exact mul_le_mul hNum hDen123 (norm_nonneg _)
    (le_trans (norm_nonneg _) hNum)

private lemma final_pincher_algebra {X A M_sub2 : ℝ}
    (hX : 2 ≤ X) (hA0 : 2 < A) (hAHi : A ≤ 2 * X) (hM : M_sub2 ≤ 3 * X) :
    2 * (8 / X ^ (2 : ℕ)) * ((6 * X) / A) +
      2 * ((8 / X) * ((6 * X) / A) + 2 * (144 / A)) * ((6 * X) / A) +
      M_sub2 *
        (((16 / X ^ (2 : ℕ)) * ((6 * X) / A) +
            2 * (8 / X) * (144 / A) +
            2 * (41472 / (X * A))) * ((6 * X) / A) +
          ((8 / X) * ((6 * X) / A) + 2 * (144 / A)) * (144 / A)) ≤
      (1700000 * X) / A ^ (2 : ℕ) := by
  have hXPos : 0 < X := by linarith
  have hAPos : 0 < A := by linarith
  have hASqPos : 0 < A ^ (2 : ℕ) := by positivity
  have hCoeffNN : 0 ≤
      ((16 / X ^ (2 : ℕ)) * ((6 * X) / A) +
        2 * (8 / X) * (144 / A) +
        2 * (41472 / (X * A))) * ((6 * X) / A) +
      ((8 / X) * ((6 * X) / A) + 2 * (144 / A)) * (144 / A) := by positivity
  have hStepM :
      M_sub2 *
        (((16 / X ^ (2 : ℕ)) * ((6 * X) / A) +
            2 * (8 / X) * (144 / A) +
            2 * (41472 / (X * A))) * ((6 * X) / A) +
          ((8 / X) * ((6 * X) / A) + 2 * (144 / A)) * (144 / A)) ≤
      (3 * X) *
        (((16 / X ^ (2 : ℕ)) * ((6 * X) / A) +
            2 * (8 / X) * (144 / A) +
            2 * (41472 / (X * A))) * ((6 * X) / A) +
          ((8 / X) * ((6 * X) / A) + 2 * (144 / A)) * (144 / A)) :=
    mul_le_mul_of_nonneg_right hM hCoeffNN
  have hTerm1 : 2 * (8 / X ^ (2 : ℕ)) * ((6 * X) / A) ≤ (96 * X) / A ^ (2 : ℕ) := by
    have hSimp : 2 * (8 / X ^ (2 : ℕ)) * ((6 * X) / A) = 96 / (X * A) := by
      field_simp [hXPos.ne', hAPos.ne']
      ring
    have hA_le_X2 : A ≤ X * X := by nlinarith
    have h96 : 96 * A ^ (2 : ℕ) ≤ 96 * X * (X * A) := by
      have hMul := mul_le_mul_of_nonneg_left hA_le_X2 (by positivity : 0 ≤ 96 * A)
      linarith [show 96 * A * A = 96 * A ^ (2 : ℕ) by ring,
        show 96 * A * (X * X) = 96 * X * (X * A) by ring]
    rw [hSimp, div_le_div_iff₀ (mul_pos hXPos hAPos) hASqPos]
    exact h96
  have hBulkEq :
      2 * ((8 / X) * ((6 * X) / A) + 2 * (144 / A)) * ((6 * X) / A) +
      (3 * X) *
        (((16 / X ^ (2 : ℕ)) * ((6 * X) / A) +
            2 * (8 / X) * (144 / A) +
            2 * (41472 / (X * A))) * ((6 * X) / A) +
          ((8 / X) * ((6 * X) / A) + 2 * (144 / A)) * (144 / A)) =
      (1685376 * X) / A ^ (2 : ℕ) := by
    field_simp [hXPos.ne', hAPos.ne']
    ring
  have hComb :
      (96 * X) / A ^ (2 : ℕ) + (1685376 * X) / A ^ (2 : ℕ) ≤ (1700000 * X) / A ^ (2 : ℕ) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hASqPos.le
    linarith
  linarith

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hJordan hEnvPincher ⟨hLogDiff, hExp1, hExp2⟩
  refine ⟨1700000, by norm_num, ?_⟩
  intro N Δ hN2 hΔGt2 hSubNyq
  let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
  have hN1 : 1 ≤ N := by omega
  have hX2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNPos : (0 : ℝ) < (N : ℝ) := by positivity
  have hAPos : 0 < |Δ| := by linarith
  have hAHi : |Δ| ≤ 2 * (N : ℝ) := by
    have hPi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    calc
      |Δ| ≤ (Real.pi / 2) * (N : ℝ) := hSubNyq
      _ ≤ (4 / 2) * (N : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hNPos.le
      _ = 2 * (N : ℝ) := by ring
  have hM2_unused : True := trivial
  let M : ℕ := (5 * N) / 2 - N / 2
  let m_k : ℕ → ℕ := fun k => N / 2 + 1 + k
  let W : ℕ → ℂ := fun k => ((w (((m_k k : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ)
  let z : ℕ → ℂ := fun k => ((m_k k : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I)
  let θ : ℕ → ℝ := fun k => Δ * Real.log (((m_k k + 1 : ℕ) : ℝ) / ((m_k k : ℕ) : ℝ))
  let r : ℕ → ℂ := fun k => Complex.exp ((θ k : ℂ) * Complex.I) - 1
  let q : ℕ → ℂ := fun k => (r k)⁻¹
  have hmPos : ∀ k : ℕ, 0 < m_k k := fun k => by dsimp [m_k]; omega
  have hm2N : ∀ k : ℕ, N ≤ 2 * m_k k := fun k => by dsimp [m_k]; omega
  have hmSucc : ∀ k : ℕ, m_k (k + 1) = m_k k + 1 := fun k => by dsimp [m_k]; omega
  have hzNorm : ∀ k ≤ M, ‖z k‖ ≤ 1 := fun k _ => (norm_nat_cpow_mul_I (hmPos k) Δ).le
  have hzStepEq : ∀ k : ℕ, z (k + 1) - z k = z k * r k := by
    intro k
    dsimp [z, r, θ]
    rw [hmSucc k]
    exact cpow_succ_sub_eq (hmPos k) Δ
  have hrLower : ∀ k < M, (|Δ| / (6 * (N : ℝ))) ≤ ‖r k‖ := by
    intro k hk
    have hmLo : N / 2 < m_k k := by dsimp [m_k]; omega
    have hmHi : m_k k + 1 ≤ 3 * N := by dsimp [m_k, M] at hk ⊢; omega
    have hJ := hJordan N (m_k k) Δ hN2 hmLo hmHi hSubNyq
    have hNormStep : ‖((m_k k + 1 : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I) -
        ((m_k k : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I)‖ = ‖r k‖ := by
      have hStep := hzStepEq k
      dsimp [z] at hStep
      rw [hmSucc k] at hStep
      rw [hStep, norm_mul, norm_nat_cpow_mul_I (hmPos k) Δ, one_mul]
    rw [hNormStep] at hJ
    have hPi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hPiPos : 0 < Real.pi := Real.pi_pos
    have hFrac : (1 / 6 : ℝ) ≤ 2 / (3 * Real.pi) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6) (by positivity)]
      linarith
    calc
      |Δ| / (6 * (N : ℝ)) = (1 / 6 : ℝ) * (|Δ| / (N : ℝ)) := by ring
      _ ≤ (2 / (3 * Real.pi)) * (|Δ| / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hFrac (by positivity)
      _ ≤ ‖r k‖ := hJ
  have hrNe : ∀ k < M, r k ≠ 0 := by
    intro k hk
    have hPos : 0 < ‖r k‖ := lt_of_lt_of_le (by positivity) (hrLower k hk)
    exact norm_pos_iff.mp hPos
  have hqB : ∀ k < M, ‖q k‖ ≤ (6 * (N : ℝ)) / |Δ| := by
    intro k hk
    dsimp [q]
    rw [norm_inv]
    have hLo := hrLower k hk
    have hLoPos : 0 < |Δ| / (6 * (N : ℝ)) := by positivity
    calc
      (‖r k‖)⁻¹ ≤ (|Δ| / (6 * (N : ℝ)))⁻¹ := inv_anti₀ hLoPos hLo
      _ = (6 * (N : ℝ)) / |Δ| := inv_div |Δ| (6 * (N : ℝ))
  have hzRec : ∀ k < M, z k = q k * (z (k + 1) - z k) := by
    intro k hk
    rw [hzStepEq k]
    dsimp [q]
    have hNe := hrNe k hk
    calc
      z k = z k * ((r k)⁻¹ * r k) := by rw [inv_mul_cancel₀ hNe, mul_one]
      _ = (r k)⁻¹ * (z k * r k) := by ring
  have hrNormUpper : ∀ k : ℕ, ‖r k‖ ≤ (2 * |Δ|) / (N : ℝ) := by
    intro k
    dsimp [r, θ]
    obtain ⟨hL0, hLHi⟩ := log_step_bounds hN1 (hm2N k)
    calc
      ‖Complex.exp (((Δ * Real.log (((m_k k + 1 : ℕ) : ℝ) / ((m_k k : ℕ) : ℝ)) : ℝ) : ℂ) *
          Complex.I) - 1‖
        ≤ |Δ * Real.log (((m_k k + 1 : ℕ) : ℝ) / ((m_k k : ℕ) : ℝ))| := hExp1 _
      _ = |Δ| * Real.log (((m_k k + 1 : ℕ) : ℝ) / ((m_k k : ℕ) : ℝ)) := by
          rw [abs_mul, abs_of_nonneg hL0]
      _ ≤ |Δ| * (2 / (N : ℝ)) := mul_le_mul_of_nonneg_left hLHi hAPos.le
      _ = (2 * |Δ|) / (N : ℝ) := by ring
  have hθDiff1 : ∀ k : ℕ, |θ (k + 1) - θ k| ≤ (4 * |Δ|) / (N : ℝ) ^ (2 : ℕ) := by
    intro k
    have hNat2 : m_k (k + 1) + 1 = m_k k + 2 := by dsimp [m_k]; omega
    have hNat1 : m_k (k + 1) = m_k k + 1 := by dsimp [m_k]; omega
    have hEq2 : ((m_k (k + 1) + 1 : ℕ) : ℝ) = ((m_k k + 2 : ℕ) : ℝ) := by exact_mod_cast hNat2
    have hEq1 : ((m_k (k + 1) : ℕ) : ℝ) = ((m_k k + 1 : ℕ) : ℝ) := by exact_mod_cast hNat1
    have hSub : θ (k + 1) - θ k =
        Δ * (Real.log (((m_k k + 2 : ℕ) : ℝ) / ((m_k k + 1 : ℕ) : ℝ)) -
          Real.log (((m_k k + 1 : ℕ) : ℝ) / ((m_k k : ℕ) : ℝ))) := by
      dsimp [θ]
      rw [hEq2, hEq1]
      ring
    rw [hSub, abs_mul]
    have hLD1 := (hLogDiff N (m_k k) hN1 (hm2N k)).1
    calc
      |Δ| * |Real.log (((m_k k + 2 : ℕ) : ℝ) / ((m_k k + 1 : ℕ) : ℝ)) -
          Real.log (((m_k k + 1 : ℕ) : ℝ) / ((m_k k : ℕ) : ℝ))|
        ≤ |Δ| * (4 / (N : ℝ) ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hLD1 hAPos.le
      _ = (4 * |Δ|) / (N : ℝ) ^ (2 : ℕ) := by ring
  have hrDiff1 : ∀ k : ℕ, ‖r (k + 1) - r k‖ ≤ (4 * |Δ|) / (N : ℝ) ^ (2 : ℕ) := by
    intro k
    dsimp [r]
    rw [exp_sub_exp_norm_eq]
    exact (hExp1 (θ (k + 1) - θ k)).trans (hθDiff1 k)
  have hqD1 : ∀ k < M - 1, ‖q (k + 1) - q k‖ ≤ 144 / |Δ| := by
    intro k hk
    have hk0 : k < M := by omega
    have hk1 : k + 1 < M := by omega
    have hb := inv_sub_inv_bound (hrNe k hk0) (hrNe (k + 1) hk1)
      (hqB k hk0) (hqB (k + 1) hk1) (hrDiff1 k) (by positivity)
    have hEq : ((4 * |Δ|) / (N : ℝ) ^ (2 : ℕ)) * ((6 * (N : ℝ)) / |Δ|) * ((6 * (N : ℝ)) / |Δ|) =
        144 / |Δ| := by
      field_simp [hNPos.ne', hAPos.ne']
      ring
    exact hb.trans_eq hEq
  have hrDiff2 : ∀ k : ℕ, ‖r (k + 2) - 2 * r (k + 1) + r k‖ ≤ (80 * |Δ|) / (N : ℝ) ^ (3 : ℕ) := by
    intro k
    dsimp [r]
    rw [exp_second_diff_norm_eq]
    let α : ℝ := θ (k + 2) - θ (k + 1)
    let β : ℝ := θ (k + 1) - θ k
    have hStep2 := hExp2 α β
    have hα : |α| ≤ (4 * |Δ|) / (N : ℝ) ^ (2 : ℕ) := hθDiff1 (k + 1)
    have hβ : |β| ≤ (4 * |Δ|) / (N : ℝ) ^ (2 : ℕ) := hθDiff1 k
    have hSqBound : ∀ u : ℝ, |u| ≤ (4 * |Δ|) / (N : ℝ) ^ (2 : ℕ) →
        u ^ (2 : ℕ) ≤ (32 * |Δ|) / (N : ℝ) ^ (3 : ℕ) := by
      intro u hu
      have h1 : u ^ (2 : ℕ) ≤ ((4 * |Δ|) / (N : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) := by
        rw [← sq_abs u]
        exact pow_le_pow_left₀ (abs_nonneg u) hu 2
      have h2 : ((4 * |Δ|) / (N : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) ≤ (32 * |Δ|) / (N : ℝ) ^ (3 : ℕ) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hPow4 : ((N : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) = (N : ℝ) ^ (4 : ℕ) := by ring
        rw [hPow4]
        have hN3Pos : 0 < (N : ℝ) ^ (3 : ℕ) := by positivity
        have hMul : 16 * |Δ| * |Δ| ≤ 16 * |Δ| * (2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hAHi (by positivity)
        have hMul2 := mul_le_mul_of_nonneg_right hMul hN3Pos.le
        linarith [show (4 * |Δ|) ^ (2 : ℕ) * (N : ℝ) ^ (3 : ℕ) =
            (16 * |Δ| * |Δ|) * (N : ℝ) ^ (3 : ℕ) by ring,
          show (16 * |Δ| * (2 * (N : ℝ))) * (N : ℝ) ^ (3 : ℕ) =
            32 * |Δ| * (N : ℝ) ^ (4 : ℕ) by ring]
      exact h1.trans h2
    have hαSq := hSqBound α hα
    have hβSq := hSqBound β hβ
    have hαβ : |α - β| ≤ (16 * |Δ|) / (N : ℝ) ^ (3 : ℕ) := by
      have hNat3 : m_k (k + 2) + 1 = m_k k + 3 := by dsimp [m_k]; omega
      have hNat2a : m_k (k + 2) = m_k k + 2 := by dsimp [m_k]; omega
      have hNat2b : m_k (k + 1) + 1 = m_k k + 2 := by dsimp [m_k]; omega
      have hNat1 : m_k (k + 1) = m_k k + 1 := by dsimp [m_k]; omega
      have hEq3 : ((m_k (k + 2) + 1 : ℕ) : ℝ) = ((m_k k + 3 : ℕ) : ℝ) := by exact_mod_cast hNat3
      have hEq2a : ((m_k (k + 2) : ℕ) : ℝ) = ((m_k k + 2 : ℕ) : ℝ) := by exact_mod_cast hNat2a
      have hEq2b : ((m_k (k + 1) + 1 : ℕ) : ℝ) = ((m_k k + 2 : ℕ) : ℝ) := by exact_mod_cast hNat2b
      have hEq1 : ((m_k (k + 1) : ℕ) : ℝ) = ((m_k k + 1 : ℕ) : ℝ) := by exact_mod_cast hNat1
      have hSub2 : α - β =
          Δ * (Real.log (((m_k k + 3 : ℕ) : ℝ) / ((m_k k + 2 : ℕ) : ℝ)) -
            2 * Real.log (((m_k k + 2 : ℕ) : ℝ) / ((m_k k + 1 : ℕ) : ℝ)) +
            Real.log (((m_k k + 1 : ℕ) : ℝ) / ((m_k k : ℕ) : ℝ))) := by
        dsimp [α, β, θ]
        rw [hEq3, hEq2a, hEq2b, hEq1]
        ring
      rw [hSub2, abs_mul]
      have hLD2 := (hLogDiff N (m_k k) hN1 (hm2N k)).2
      calc
        |Δ| * |Real.log (((m_k k + 3 : ℕ) : ℝ) / ((m_k k + 2 : ℕ) : ℝ)) -
            2 * Real.log (((m_k k + 2 : ℕ) : ℝ) / ((m_k k + 1 : ℕ) : ℝ)) +
            Real.log (((m_k k + 1 : ℕ) : ℝ) / ((m_k k : ℕ) : ℝ))|
          ≤ |Δ| * (16 / (N : ℝ) ^ (3 : ℕ)) := mul_le_mul_of_nonneg_left hLD2 hAPos.le
        _ = (16 * |Δ|) / (N : ℝ) ^ (3 : ℕ) := by ring
    calc
      ‖(Complex.exp (((θ (k + 2) - θ (k + 1) : ℝ) : ℂ) * Complex.I) - 1) +
          (Complex.exp (((-(θ (k + 1) - θ k) : ℝ) : ℂ) * Complex.I) - 1)‖
        ≤ α ^ (2 : ℕ) + β ^ (2 : ℕ) + |α - β| := hStep2
      _ ≤ (32 * |Δ|) / (N : ℝ) ^ (3 : ℕ) + (32 * |Δ|) / (N : ℝ) ^ (3 : ℕ) +
          (16 * |Δ|) / (N : ℝ) ^ (3 : ℕ) := add_le_add (add_le_add hαSq hβSq) hαβ
      _ = (80 * |Δ|) / (N : ℝ) ^ (3 : ℕ) := by ring
  have hqD2 : ∀ k < M - 2, ‖q (k + 2) - 2 * q (k + 1) + q k‖ ≤ 41472 / ((N : ℝ) * |Δ|) := by
    intro k hk
    have hk0 : k < M := by omega
    have hk1 : k + 1 < M := by omega
    have hk2 : k + 2 < M := by omega
    have hb := inv_second_diff_bound (hrNe k hk0) (hrNe (k + 1) hk1) (hrNe (k + 2) hk2)
      (hqB k hk0) (hqB (k + 1) hk1) (hqB (k + 2) hk2)
      (hrNormUpper (k + 1)) (hrDiff1 k) (hrDiff1 (k + 1)) (hrDiff2 k) (by positivity)
    have hEq :
        (((2 * |Δ|) / (N : ℝ)) * ((80 * |Δ|) / (N : ℝ) ^ (3 : ℕ)) +
          2 * ((4 * |Δ|) / (N : ℝ) ^ (2 : ℕ)) * ((4 * |Δ|) / (N : ℝ) ^ (2 : ℕ))) *
        (((6 * (N : ℝ)) / |Δ|) * ((6 * (N : ℝ)) / |Δ|) * ((6 * (N : ℝ)) / |Δ|)) =
        41472 / ((N : ℝ) * |Δ|) := by
      field_simp [hNPos.ne', hAPos.ne']
      ring
    exact hb.trans_eq hEq
  obtain ⟨hM3N, hReindex, hPincher⟩ := hEnvPincher N z q
    ((6 * (N : ℝ)) / |Δ|) (144 / |Δ|) (41472 / ((N : ℝ) * |Δ|))
    hN2 (by positivity) (by positivity) (by positivity)
    hzNorm hzRec hqB hqD1 hqD2
  have hRewSum :
      (∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
          ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ ((Δ : ℂ) * Complex.I)) =
        ∑ k ∈ Finset.range M, W k * z k :=
    hReindex (fun n => ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ ((Δ : ℂ) * Complex.I))
  rw [hRewSum]
  have hMSubLe : ((M - 2 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
    have hNat : M - 2 ≤ 3 * N := by omega
    exact_mod_cast hNat
  have hAlg := final_pincher_algebra hX2 hΔGt2 hAHi hMSubLe
  rw [sq_abs] at hAlg
  exact hPincher.trans hAlg
