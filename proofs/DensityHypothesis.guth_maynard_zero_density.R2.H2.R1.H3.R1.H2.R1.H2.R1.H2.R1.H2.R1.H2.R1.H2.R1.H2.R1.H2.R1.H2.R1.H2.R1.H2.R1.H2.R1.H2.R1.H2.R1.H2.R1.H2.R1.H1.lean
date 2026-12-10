import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Positive-Shift Folding, Self-Adjoint Hollow-Gram Square, & Cubic Bootstrap

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.
-/

open Finset
open scoped BigOperators

private lemma star_nat_cpow_mul_I {n : ℕ} (hn : 1 ≤ n) (Δ : ℝ) :
    star ((n : ℂ) ^ ((Δ : ℂ) * Complex.I)) =
      (n : ℂ) ^ (((-Δ : ℝ) : ℂ) * Complex.I) := by
  have hnPosNat : 0 < n := by omega
  have hnPosR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPosNat
  have hnNe : (n : ℂ) ≠ 0 := by exact_mod_cast hnPosNat.ne'
  rw [Complex.cpow_def_of_ne_zero hnNe, Complex.cpow_def_of_ne_zero hnNe]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_log hnPosR.le, Complex.star_def,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma nat_cpow_neg_add_mul_I {n : ℕ} (hn : 1 ≤ n) (t₁ t₂ : ℝ) :
    (n : ℂ) ^ (-((t₁ : ℂ) * Complex.I)) * (n : ℂ) ^ ((t₂ : ℂ) * Complex.I) =
      (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
  have hnPosNat : 0 < n := by omega
  have hnNe : (n : ℂ) ≠ 0 := by exact_mod_cast hnPosNat.ne'
  rw [Complex.cpow_def_of_ne_zero hnNe, Complex.cpow_def_of_ne_zero hnNe,
    Complex.cpow_def_of_ne_zero hnNe, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma nat_cpow_cancel_diag {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-((t : ℂ) * Complex.I)) * (n : ℂ) ^ ((t : ℂ) * Complex.I) = 1 := by
  rw [nat_cpow_neg_add_mul_I hn t t, sub_self, Complex.ofReal_zero, zero_mul, Complex.cpow_zero]

private lemma norm_sq_sub_complex (a b : ℂ) :
    ‖a - b‖ ^ (2 : ℕ) = ‖a‖ ^ (2 : ℕ) - 2 * (star b * a).re + ‖b‖ ^ (2 : ℕ) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma cube_le_cube_imp_le {A B : ℝ} (hB : 0 ≤ B) (h3 : A ^ (3 : ℕ) ≤ B ^ (3 : ℕ)) :
    A ≤ B := by
  by_contra hlt
  have hlt' : B < A := lt_of_not_ge hlt
  have hStrict : B ^ (3 : ℕ) < A ^ (3 : ℕ) := pow_lt_pow_left₀ hlt' hB (by norm_num : 3 ≠ 0)
  linarith

private lemma cs_quarter (u a : ℝ) :
    u * a ≤ (1 / 4 : ℝ) * u ^ (2 : ℕ) + a ^ (2 : ℕ) := by
  nlinarith [sq_nonneg ((1 / 2 : ℝ) * u - a)]

private lemma cubic_root_step {X W_card V C_diag Λ : ℝ}
    (hXPos : 0 < X) (hV : 0 < V) (hCdiag : 0 < C_diag) (hΛNN : 0 ≤ Λ)
    (hCubic : W_card ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * X ^ (3 : ℕ)) ≤
      (C_diag * X + 2 * Λ) * (Λ ^ (2 : ℕ) + X ^ (2 : ℕ))) :
    W_card * V ^ (2 : ℕ) ≤ 2 * (C_diag + 3) * X * (Λ + X) := by
  have hDenPos : 0 < 4 * X ^ (3 : ℕ) := by positivity
  have hClear0 := (div_le_iff₀ hDenPos).mp hCubic
  have hClear : W_card ^ (3 : ℕ) * V ^ (6 : ℕ) ≤
      4 * X ^ (3 : ℕ) * ((C_diag * X + 2 * Λ) * (Λ ^ (2 : ℕ) + X ^ (2 : ℕ))) := by linarith
  have hPoly1 : C_diag * X + 2 * Λ ≤ (C_diag + 3) * (Λ + X) := by nlinarith
  have hPoly2 : Λ ^ (2 : ℕ) + X ^ (2 : ℕ) ≤ (Λ + X) ^ (2 : ℕ) := by
    nlinarith [mul_nonneg hΛNN hXPos.le]
  have hProdLe :
      (C_diag * X + 2 * Λ) * (Λ ^ (2 : ℕ) + X ^ (2 : ℕ)) ≤
        (C_diag + 3) * (Λ + X) ^ (3 : ℕ) := by
    calc
      (C_diag * X + 2 * Λ) * (Λ ^ (2 : ℕ) + X ^ (2 : ℕ))
        ≤ ((C_diag + 3) * (Λ + X)) * (Λ + X) ^ (2 : ℕ) :=
          mul_le_mul hPoly1 hPoly2 (by positivity) (by positivity)
      _ = (C_diag + 3) * (Λ + X) ^ (3 : ℕ) := by ring
  have hK2Ge : 9 ≤ (C_diag + 3) ^ (2 : ℕ) := by nlinarith
  have hK3Ge : 4 * (C_diag + 3) ≤ 8 * (C_diag + 3) ^ (3 : ℕ) := by
    have hm := mul_le_mul_of_nonneg_right hK2Ge (by positivity : 0 ≤ C_diag + 3)
    linarith [show (C_diag + 3) ^ (2 : ℕ) * (C_diag + 3) = (C_diag + 3) ^ (3 : ℕ) by ring]
  have hScale :
      4 * X ^ (3 : ℕ) * ((C_diag + 3) * (Λ + X) ^ (3 : ℕ)) ≤
        (2 * (C_diag + 3) * X * (Λ + X)) ^ (3 : ℕ) := by
    have hNonneg : 0 ≤ X ^ (3 : ℕ) * (Λ + X) ^ (3 : ℕ) := by positivity
    have hm := mul_le_mul_of_nonneg_right hK3Ge hNonneg
    linarith [show (4 * (C_diag + 3)) * (X ^ (3 : ℕ) * (Λ + X) ^ (3 : ℕ)) =
        4 * X ^ (3 : ℕ) * ((C_diag + 3) * (Λ + X) ^ (3 : ℕ)) by ring,
      show (8 * (C_diag + 3) ^ (3 : ℕ)) * (X ^ (3 : ℕ) * (Λ + X) ^ (3 : ℕ)) =
        (2 * (C_diag + 3) * X * (Λ + X)) ^ (3 : ℕ) by ring]
  have hCubeUpper :
      (W_card * V ^ (2 : ℕ)) ^ (3 : ℕ) ≤ (2 * (C_diag + 3) * X * (Λ + X)) ^ (3 : ℕ) := by
    calc
      (W_card * V ^ (2 : ℕ)) ^ (3 : ℕ) = W_card ^ (3 : ℕ) * V ^ (6 : ℕ) := by ring
      _ ≤ 4 * X ^ (3 : ℕ) * ((C_diag * X + 2 * Λ) * (Λ ^ (2 : ℕ) + X ^ (2 : ℕ))) := hClear
      _ ≤ 4 * X ^ (3 : ℕ) * ((C_diag + 3) * (Λ + X) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_left hProdLe (by positivity)
      _ ≤ (2 * (C_diag + 3) * X * (Λ + X)) ^ (3 : ℕ) := hScale
  exact cube_le_cube_imp_le (by positivity) hCubeUpper

private lemma rpow_squares_step {R X V T : ℝ} (hXPos : 0 < X) (hV : 0 < V) (hTPos : 0 < T) :
    X ^ (2 : ℕ) / V ^ (2 : ℕ) = X ^ (2 : ℕ) * V ^ (-2 : ℝ) ∧
    (R * X * X ^ (4 / 5 : ℝ) / V ^ (2 : ℕ)) ^ (2 : ℕ) =
      R ^ (2 : ℕ) * (X ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ)) ∧
    (R * Real.sqrt T * X * X ^ (1 / 5 : ℝ) / V ^ (2 : ℕ)) ^ (2 : ℕ) =
      R ^ (2 : ℕ) * (T * X ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)) := by
  have hV2Inv : X ^ (2 : ℕ) / V ^ (2 : ℕ) = X ^ (2 : ℕ) * V ^ (-2 : ℝ) := by
    have hNeg2 : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by ring
    rw [hNeg2, Real.rpow_neg hV.le, Real.rpow_natCast, div_eq_mul_inv]
  have hV4Inv : ∀ Y : ℝ, Y / (V ^ (2 : ℕ)) ^ (2 : ℕ) = Y * V ^ (-4 : ℝ) := by
    intro Y
    have hNeg4 : (-4 : ℝ) = -((4 : ℕ) : ℝ) := by ring
    have hPow4 : (V ^ (2 : ℕ)) ^ (2 : ℕ) = V ^ (4 : ℕ) := by ring
    rw [hPow4, hNeg4, Real.rpow_neg hV.le, Real.rpow_natCast, div_eq_mul_inv]
  have hExp1 : (X ^ (4 / 5 : ℝ)) ^ (2 : ℕ) = X ^ (8 / 5 : ℝ) := by
    rw [← Real.rpow_natCast (X ^ (4 / 5 : ℝ)) 2, ← Real.rpow_mul hXPos.le]
    congr 1; ring
  have hExp1b : X ^ (2 : ℕ) * X ^ (8 / 5 : ℝ) = X ^ (18 / 5 : ℝ) := by
    rw [← Real.rpow_natCast X 2, ← Real.rpow_add hXPos]
    congr 1; ring
  have hExp2 : (X ^ (1 / 5 : ℝ)) ^ (2 : ℕ) = X ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_natCast (X ^ (1 / 5 : ℝ)) 2, ← Real.rpow_mul hXPos.le]
    congr 1; ring
  have hExp2b : X ^ (2 : ℕ) * X ^ (2 / 5 : ℝ) = X ^ (12 / 5 : ℝ) := by
    rw [← Real.rpow_natCast X 2, ← Real.rpow_add hXPos]
    congr 1; ring
  refine ⟨hV2Inv, ?_, ?_⟩
  · rw [div_pow, hV4Inv]
    calc
      (R * X * X ^ (4 / 5 : ℝ)) ^ (2 : ℕ) * V ^ (-4 : ℝ)
        = R ^ (2 : ℕ) * (X ^ (2 : ℕ) * (X ^ (4 / 5 : ℝ)) ^ (2 : ℕ)) * V ^ (-4 : ℝ) := by ring
      _ = R ^ (2 : ℕ) * X ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) := by rw [hExp1, hExp1b]
      _ = R ^ (2 : ℕ) * (X ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ)) := by ring
  · rw [div_pow, hV4Inv]
    have hTSqrtSq : Real.sqrt T ^ (2 : ℕ) = T := Real.sq_sqrt hTPos.le
    calc
      (R * Real.sqrt T * X * X ^ (1 / 5 : ℝ)) ^ (2 : ℕ) * V ^ (-4 : ℝ)
        = R ^ (2 : ℕ) * Real.sqrt T ^ (2 : ℕ) *
            (X ^ (2 : ℕ) * (X ^ (1 / 5 : ℝ)) ^ (2 : ℕ)) * V ^ (-4 : ℝ) := by ring
      _ = R ^ (2 : ℕ) * T * X ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ) := by
          rw [hTSqrtSq, hExp2, hExp2b]
      _ = R ^ (2 : ℕ) * (T * X ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)) := by ring

private lemma cubic_bootstrap_aux {X W_card V T C_diag B Λ : ℝ}
    (hX1 : 1 ≤ X) (hW0 : 0 ≤ W_card) (hV : 0 < V) (hT1 : 1 ≤ T)
    (hCdiag : 0 < C_diag) (hB1 : 1 ≤ B)
    (hΛDef : Λ = B * (X + Real.sqrt W_card * X ^ (4 / 5 : ℝ) +
      Real.sqrt W_card * Real.sqrt T * X ^ (1 / 5 : ℝ)))
    (hCubic : W_card ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * X ^ (3 : ℕ)) ≤
      (C_diag * X + 2 * Λ) * (Λ ^ (2 : ℕ) + X ^ (2 : ℕ))) :
    W_card ≤ 64 * (C_diag + 3) ^ (2 : ℕ) * B ^ (2 : ℕ) *
      (X ^ (2 : ℕ) * V ^ (-2 : ℝ) +
        X ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
        T * X ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)) := by
  have hXPos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hTPos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hΛNN : 0 ≤ Λ := by rw [hΛDef]; positivity
  have hRoot := cubic_root_step hXPos hV hCdiag hΛNN hCubic
  have hΛPlusX :
      Λ + X ≤ 2 * B * (X + Real.sqrt W_card * X ^ (4 / 5 : ℝ) +
        Real.sqrt W_card * Real.sqrt T * X ^ (1 / 5 : ℝ)) := by
    rw [hΛDef]
    have hTermNN : 0 ≤ Real.sqrt W_card * X ^ (4 / 5 : ℝ) +
        Real.sqrt W_card * Real.sqrt T * X ^ (1 / 5 : ℝ) := by positivity
    nlinarith
  have hLinearAux : ∀ S A₁ A₂ : ℝ,
      W_card ≤ S + Real.sqrt W_card * A₁ + Real.sqrt W_card * A₂ →
      W_card ≤ 2 * S + 2 * A₁ ^ (2 : ℕ) + 2 * A₂ ^ (2 : ℕ) := by
    intro S A₁ A₂ hIn
    have h1 := cs_quarter (Real.sqrt W_card) A₁
    have h2 := cs_quarter (Real.sqrt W_card) A₂
    rw [Real.sq_sqrt hW0] at h1 h2
    linarith
  have hMul : W_card * V ^ (2 : ℕ) ≤
      (4 * (C_diag + 3) * B) * X * (X + Real.sqrt W_card * X ^ (4 / 5 : ℝ) +
        Real.sqrt W_card * Real.sqrt T * X ^ (1 / 5 : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hΛPlusX (by positivity : 0 ≤ 2 * (C_diag + 3) * X)
    linarith [show (2 * (C_diag + 3) * X) * (2 * B * (X + Real.sqrt W_card * X ^ (4 / 5 : ℝ) +
        Real.sqrt W_card * Real.sqrt T * X ^ (1 / 5 : ℝ))) =
      (4 * (C_diag + 3) * B) * X * (X + Real.sqrt W_card * X ^ (4 / 5 : ℝ) +
        Real.sqrt W_card * Real.sqrt T * X ^ (1 / 5 : ℝ)) by ring]
  have hVSqPos : 0 < V ^ (2 : ℕ) := by positivity
  have hDiv := (le_div_iff₀ hVSqPos).mpr hMul
  have hExpandDiv :
      (4 * (C_diag + 3) * B) * X * (X + Real.sqrt W_card * X ^ (4 / 5 : ℝ) +
          Real.sqrt W_card * Real.sqrt T * X ^ (1 / 5 : ℝ)) / V ^ (2 : ℕ) =
      ((4 * (C_diag + 3) * B) * (X ^ (2 : ℕ) / V ^ (2 : ℕ))) +
        Real.sqrt W_card * ((4 * (C_diag + 3) * B) * X * X ^ (4 / 5 : ℝ) / V ^ (2 : ℕ)) +
        Real.sqrt W_card *
          ((4 * (C_diag + 3) * B) * Real.sqrt T * X * X ^ (1 / 5 : ℝ) / V ^ (2 : ℕ)) := by ring
  rw [hExpandDiv] at hDiv
  have hWSolved := hLinearAux
    ((4 * (C_diag + 3) * B) * (X ^ (2 : ℕ) / V ^ (2 : ℕ)))
    ((4 * (C_diag + 3) * B) * X * X ^ (4 / 5 : ℝ) / V ^ (2 : ℕ))
    ((4 * (C_diag + 3) * B) * Real.sqrt T * X * X ^ (1 / 5 : ℝ) / V ^ (2 : ℕ)) hDiv
  obtain ⟨hV2Inv, hA₁Sq, hA₂Sq⟩ :=
    rpow_squares_step (R := 4 * (C_diag + 3) * B) hXPos hV hTPos
  rw [hV2Inv, hA₁Sq, hA₂Sq] at hWSolved
  have hRGe1 : 1 ≤ 4 * (C_diag + 3) * B := by nlinarith
  have h2RLe : 2 * (4 * (C_diag + 3) * B) ≤ 2 * (4 * (C_diag + 3) * B) ^ (2 : ℕ) := by nlinarith
  have hTerm1Le :
      2 * ((4 * (C_diag + 3) * B) * (X ^ (2 : ℕ) * V ^ (-2 : ℝ))) ≤
        2 * (4 * (C_diag + 3) * B) ^ (2 : ℕ) * (X ^ (2 : ℕ) * V ^ (-2 : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right h2RLe (by positivity : 0 ≤ X ^ (2 : ℕ) * V ^ (-2 : ℝ))
    linarith
  have hCoeffLe :
      2 * (4 * (C_diag + 3) * B) ^ (2 : ℕ) ≤ 64 * (C_diag + 3) ^ (2 : ℕ) * B ^ (2 : ℕ) := by
    have hNN : 0 ≤ (C_diag + 3) ^ (2 : ℕ) * B ^ (2 : ℕ) := by positivity
    linarith [show 2 * (4 * (C_diag + 3) * B) ^ (2 : ℕ) =
        32 * ((C_diag + 3) ^ (2 : ℕ) * B ^ (2 : ℕ)) by ring,
      show 64 * (C_diag + 3) ^ (2 : ℕ) * B ^ (2 : ℕ) =
        64 * ((C_diag + 3) ^ (2 : ℕ) * B ^ (2 : ℕ)) by ring]
  have hSumNN :
      0 ≤ X ^ (2 : ℕ) * V ^ (-2 : ℝ) +
        X ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
        T * X ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ) := by positivity
  calc
    W_card ≤ 2 * (4 * (C_diag + 3) * B) ^ (2 : ℕ) *
        (X ^ (2 : ℕ) * V ^ (-2 : ℝ) +
          X ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
          T * X ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)) := by linarith
    _ ≤ 64 * (C_diag + 3) ^ (2 : ℕ) * B ^ (2 : ℕ) *
        (X ^ (2 : ℕ) * V ^ (-2 : ℝ) +
          X ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
          T * X ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hCoeffLe hSumNN

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro W h L J a hL hJ1
    let K : ℝ → ℂ := fun Δ =>
      ∑ n ∈ J, ((a n : ℝ) : ℂ) * (n : ℂ) ^ ((Δ : ℂ) * Complex.I)
    have hStarK : ∀ Δ : ℝ, star (K Δ) = K (-Δ) := by
      intro Δ
      change star (∑ n ∈ J, ((a n : ℝ) : ℂ) * (n : ℂ) ^ ((Δ : ℂ) * Complex.I)) =
        ∑ n ∈ J, ((a n : ℝ) : ℂ) * (n : ℂ) ^ (((-Δ : ℝ) : ℂ) * Complex.I)
      rw [star_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [star_mul, star_nat_cpow_mul_I (hJ1 n hn)]
      have hReal : star ((a n : ℝ) : ℂ) = ((a n : ℝ) : ℂ) := Complex.conj_ofReal (a n)
      rw [hReal]
      ring
    have hSplitIf : ∀ t₁ t₂ : ℝ,
        (if L < |t₂ - t₁| then K (t₂ - t₁) else 0) =
          (if L < t₂ - t₁ then K (t₂ - t₁) else 0) +
          (if L < t₁ - t₂ then K (t₂ - t₁) else 0) := by
      intro t₁ t₂
      by_cases h1 : L < t₂ - t₁
      · have h2 : ¬ (L < t₁ - t₂) := by linarith
        have hAbs : L < |t₂ - t₁| := by
          rw [abs_of_pos (lt_of_le_of_lt hL h1)]
          exact h1
        simp [h1, h2, hAbs]
      · by_cases h2 : L < t₁ - t₂
        · have hNeg : t₂ - t₁ < 0 := by linarith
          have hAbs : L < |t₂ - t₁| := by
            rw [abs_of_neg hNeg]
            linarith
          simp [h1, h2, hAbs]
        · have hNotAbs : ¬ (L < |t₂ - t₁|) := by
            intro hAbs
            rcases lt_abs.mp hAbs with hp | hn
            · exact h1 hp
            · exact h2 (by linarith)
          simp [h1, h2, hNotAbs]
    have hPointwise : ∀ t₁ t₂ : ℝ,
        (star (h t₁) * h t₂ * (if L < |t₂ - t₁| then K (t₂ - t₁) else 0)).re =
          (star (h t₁) * h t₂ * (if L < t₂ - t₁ then K (t₂ - t₁) else 0)).re +
          (star (h t₁) * h t₂ * (if L < t₁ - t₂ then K (t₂ - t₁) else 0)).re := by
      intro t₁ t₂
      rw [hSplitIf t₁ t₂, mul_add, Complex.add_re]
    change (∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (h t₁) * h t₂ * (if L < |t₂ - t₁| then K (t₂ - t₁) else 0)).re) =
      2 * ∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (h t₁) * h t₂ * (if L < t₂ - t₁ then K (t₂ - t₁) else 0)).re
    simp_rw [hPointwise, Finset.sum_add_distrib]
    have hSwap :
        (∑ x ∈ W, ∑ y ∈ W,
          (star (h x) * h y * (if L < x - y then K (y - x) else 0)).re) =
        (∑ t₁ ∈ W, ∑ t₂ ∈ W,
          (star (h t₁) * h t₂ * (if L < t₂ - t₁ then K (t₂ - t₁) else 0)).re) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t₁ _
      apply Finset.sum_congr rfl
      intro t₂ _
      by_cases hgt : L < t₂ - t₁
      · simp only [if_pos hgt]
        have hNegEq : t₁ - t₂ = -(t₂ - t₁) := by ring
        rw [hNegEq, ← hStarK (t₂ - t₁)]
        have hConjEq : star (h t₂) * h t₁ * star (K (t₂ - t₁)) =
            (starRingEnd ℂ) (star (h t₁) * h t₂ * K (t₂ - t₁)) := by
          simp only [Complex.star_def, map_mul, Complex.conj_conj]
          ring
        rw [hConjEq, Complex.conj_re]
      · simp [hgt]
    rw [hSwap]
    ring
  · intro N Λ W u hΛ huNorm hOp
    let I := Finset.Ioc N (2 * N)
    let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
      ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
    let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
    let F : (ℝ → ℂ) → ℕ → ℂ := fun v n =>
      ∑ t ∈ W, v t * (n : ℂ) ^ ((t : ℂ) * Complex.I)
    let P : (ℝ → ℂ) → ℝ → ℂ := fun v t₁ =>
      ∑ n ∈ I, (n : ℂ) ^ (-((t₁ : ℂ) * Complex.I)) * F v n
    have hIcard : I.card = N := by
      dsimp [I]
      rw [Nat.card_Ioc]
      omega
    have hI1 : ∀ n ∈ I, 1 ≤ n := by
      intro n hn
      dsimp [I] at hn
      simp only [Finset.mem_Ioc] at hn
      omega
    have hPuDecomp : ∀ t₁ ∈ W, P u t₁ = (N : ℂ) * u t₁ + h t₁ := by
      intro t₁ ht₁
      dsimp [P, F, h, H]
      have hSwap :
          (∑ n ∈ I, (n : ℂ) ^ (-((t₁ : ℂ) * Complex.I)) *
              ∑ t₂ ∈ W, u t₂ * (n : ℂ) ^ ((t₂ : ℂ) * Complex.I)) =
            ∑ t₂ ∈ W, (∑ n ∈ I,
              (n : ℂ) ^ (-((t₁ : ℂ) * Complex.I)) * (n : ℂ) ^ ((t₂ : ℂ) * Complex.I)) * u t₂ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t₂ _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        ring
      rw [hSwap]
      have hSplitTerm : ∀ t₂ ∈ W,
          (∑ n ∈ I, (n : ℂ) ^ (-((t₁ : ℂ) * Complex.I)) * (n : ℂ) ^ ((t₂ : ℂ) * Complex.I)) * u t₂ =
            (if t₂ = t₁ then (N : ℂ) * u t₁ else 0) +
            (if t₁ = t₂ then 0 else
              ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) * u t₂ := by
        intro t₂ _
        by_cases heq : t₂ = t₁
        · subst heq
          simp only [↓reduceIte, zero_mul, add_zero]
          have hOnes : (∑ n ∈ I, (n : ℂ) ^ (-((t₂ : ℂ) * Complex.I)) *
              (n : ℂ) ^ ((t₂ : ℂ) * Complex.I)) = (N : ℂ) := by
            have hEach : ∀ n ∈ I,
                (n : ℂ) ^ (-((t₂ : ℂ) * Complex.I)) * (n : ℂ) ^ ((t₂ : ℂ) * Complex.I) = 1 :=
              fun n hn => nat_cpow_cancel_diag (hI1 n hn) t₂
            rw [Finset.sum_congr rfl hEach, Finset.sum_const, hIcard, nsmul_eq_mul, mul_one]
          rw [hOnes]
        · have hne2 : t₁ ≠ t₂ := fun h' => heq h'.symm
          simp only [heq, hne2, ↓reduceIte, zero_add]
          congr 1
          apply Finset.sum_congr rfl
          intro n hn
          exact nat_cpow_neg_add_mul_I (hI1 n hn) t₁ t₂
      rw [Finset.sum_congr rfl hSplitTerm, Finset.sum_add_distrib, Finset.sum_ite_eq' W t₁,
        if_pos ht₁]
    have hAdjId : ∀ w v : ℝ → ℂ,
        (∑ t₁ ∈ W, star (w t₁) * P v t₁) = ∑ n ∈ I, star (F w n) * F v n := by
      intro w v
      dsimp [P, F]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_comm, map_sum]
      apply Finset.sum_congr rfl
      intro t₂ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t₁ _
      have hStarFn : (starRingEnd ℂ) ((n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) =
          star ((n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) :=
        congr_fun Complex.star_def.symm _
      rw [map_mul, hStarFn, star_nat_cpow_mul_I (hI1 n hn)]
      have hNegCast : ((-t₁ : ℝ) : ℂ) * Complex.I = -((t₁ : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hNegCast]
      ring
    let E₁ : ℝ := ∑ n ∈ I, ‖F u n‖ ^ (2 : ℕ)
    have hE₁NN : 0 ≤ E₁ := by dsimp [E₁]; positivity
    have hE₁LeΛ : E₁ ≤ Λ := by
      have hb := hOp u
      rw [huNorm, mul_one] at hb
      exact hb
    have hInnerU : (∑ t₁ ∈ W, (star (u t₁) * P u t₁).re) = E₁ := by
      rw [← Complex.re_sum, hAdjId u u, Complex.re_sum]
      dsimp [E₁]
      apply Finset.sum_congr rfl
      intro n _
      rw [Complex.sq_norm]
      change ((starRingEnd ℂ) (F u n) * F u n).re = _
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    let S₂ : ℝ := ∑ t₁ ∈ W, ‖P u t₁‖ ^ (2 : ℕ)
    have hS₂NN : 0 ≤ S₂ := by dsimp [S₂]; positivity
    have hS₂Eq : S₂ = ∑ n ∈ I, (star (F (P u) n) * F u n).re := by
      have hLHS : S₂ = (∑ t₁ ∈ W, star (P u t₁) * P u t₁).re := by
        dsimp [S₂]
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro t₁ _
        rw [Complex.sq_norm]
        change _ = ((starRingEnd ℂ) (P u t₁) * P u t₁).re
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [hLHS, hAdjId (P u) u, Complex.re_sum]
    have hS₂CS : S₂ ≤ ∑ n ∈ I, ‖F (P u) n‖ * ‖F u n‖ := by
      rw [hS₂Eq]
      apply Finset.sum_le_sum
      intro n _
      calc
        (star (F (P u) n) * F u n).re ≤ ‖star (F (P u) n) * F u n‖ := Complex.re_le_norm _
        _ = ‖F (P u) n‖ * ‖F u n‖ := by rw [norm_mul, norm_star]
    have hS₂Sq : S₂ ^ (2 : ℕ) ≤ Λ * S₂ * E₁ := by
      have h1 : S₂ ^ (2 : ℕ) ≤ (∑ n ∈ I, ‖F (P u) n‖ * ‖F u n‖) ^ (2 : ℕ) :=
        pow_le_pow_left₀ hS₂NN hS₂CS 2
      have h2 : (∑ n ∈ I, ‖F (P u) n‖ * ‖F u n‖) ^ (2 : ℕ) ≤
          (∑ n ∈ I, ‖F (P u) n‖ ^ (2 : ℕ)) * E₁ :=
        Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖F (P u) n‖) (fun n => ‖F u n‖)
      have h3 : (∑ n ∈ I, ‖F (P u) n‖ ^ (2 : ℕ)) * E₁ ≤ (Λ * S₂) * E₁ :=
        mul_le_mul_of_nonneg_right (hOp (P u)) hE₁NN
      exact h1.trans (h2.trans h3)
    have hS₂Le : S₂ ≤ Λ * E₁ := by
      rcases eq_or_lt_of_le hS₂NN with hZero | hPos
      · rw [← hZero]; positivity
      · nlinarith
    have hExpandH : (∑ t₁ ∈ W, ‖h t₁‖ ^ (2 : ℕ)) = S₂ - 2 * (N : ℝ) * E₁ + (N : ℝ) ^ (2 : ℕ) := by
      have hEach : ∀ t₁ ∈ W,
          ‖h t₁‖ ^ (2 : ℕ) =
            ‖P u t₁‖ ^ (2 : ℕ) - 2 * (N : ℝ) * (star (u t₁) * P u t₁).re +
              (N : ℝ) ^ (2 : ℕ) * ‖u t₁‖ ^ (2 : ℕ) := by
        intro t₁ ht₁
        have hhEq : h t₁ = P u t₁ - (N : ℂ) * u t₁ := by
          linear_combination -(hPuDecomp t₁ ht₁)
        rw [hhEq, norm_sq_sub_complex, norm_mul, Complex.norm_natCast, mul_pow]
        have hStarN : (star ((N : ℂ) * u t₁) * P u t₁).re =
            (N : ℝ) * (star (u t₁) * P u t₁).re := by
          have hComm : star ((N : ℂ) * u t₁) * P u t₁ =
              ((N : ℝ) : ℂ) * (star (u t₁) * P u t₁) := by
            simp only [Complex.star_def, map_mul, map_natCast]
            push_cast
            ring
          rw [hComm, Complex.re_ofReal_mul]
        rw [hStarN]
        ring
      rw [Finset.sum_congr rfl hEach, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hInnerU, huNorm, mul_one]
    change (∑ t₁ ∈ W, ‖h t₁‖ ^ (2 : ℕ)) ≤ Λ ^ (2 : ℕ) + (N : ℝ) ^ (2 : ℕ)
    rw [hExpandH]
    rcases le_or_gt Λ (2 * (N : ℝ)) with hLe2N | hGt2N
    · have hNegTerm : (Λ - 2 * (N : ℝ)) * E₁ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hE₁NN
      nlinarith [sq_nonneg Λ]
    · have hPosTerm : (Λ - 2 * (N : ℝ)) * E₁ ≤ (Λ - 2 * (N : ℝ)) * Λ :=
        mul_le_mul_of_nonneg_left hE₁LeΛ (by linarith)
      have hNPNN : 0 ≤ (N : ℝ) * Λ := by positivity
      nlinarith
  · intro N W_card V T C_diag B hN1 hW0 hV hT1 hCdiag hB1 Λ hCubic
    have hX1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    exact cubic_bootstrap_aux hX1 hW0 hV hT1 hCdiag hB1 rfl hCubic
