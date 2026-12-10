import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Small-Shift Closure & Sub-Nyquist Jordan Chord Bound

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.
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

private lemma jordan_chord_lower_bound {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    (2 / Real.pi) * |θ| ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := by
  let φ : ℝ := θ / 2
  have hFactor : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      Complex.exp ((φ : ℂ) * Complex.I) * (((2 * Real.sin φ : ℝ) : ℂ) * Complex.I) := by
    have h1 : (θ : ℂ) * Complex.I = (φ : ℂ) * Complex.I + (φ : ℂ) * Complex.I := by
      dsimp [φ]; push_cast; ring
    have h2 : (1 : ℂ) = Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      have hZero : (φ : ℂ) * Complex.I + ((-φ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [hZero, Complex.exp_zero]
    rw [h1, Complex.exp_add, h2, ← mul_sub]
    congr 1
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hUnit : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
  rw [hFactor, norm_mul, hUnit, one_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hAbsφLe : |φ| ≤ Real.pi / 2 := by
    dsimp [φ]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hSinGe : (2 / Real.pi) * |φ| ≤ Real.sin |φ| :=
    Real.mul_le_sin (abs_nonneg φ) hAbsφLe
  have hSinAbsNN : 0 ≤ Real.sin |φ| := le_trans (by positivity) hSinGe
  have hAbsSinEq : |Real.sin φ| = Real.sin |φ| := by
    rcases le_total 0 φ with h0 | hNeg
    · have hSinNN : 0 ≤ Real.sin φ := by rwa [abs_of_nonneg h0] at hSinAbsNN
      rw [abs_of_nonneg h0, abs_of_nonneg hSinNN]
    · have hNegSin : Real.sin φ = -Real.sin |φ| := by
        rw [abs_of_nonpos hNeg, Real.sin_neg, neg_neg]
      rw [hNegSin, abs_neg, abs_of_nonneg hSinAbsNN]
  rw [hAbsSinEq]
  have hAbsθ : |θ| = 2 * |φ| := by
    dsimp [φ]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [hAbsθ]
  linarith

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro N Δ hN2 hΔNe hΔLe2
    let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
    let J := Finset.Ioc (N / 2) ((5 * N) / 2)
    have hNPos : (0 : ℝ) < (N : ℝ) := by positivity
    have hTermLe2 : ∀ n ∈ J,
        ‖((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ ((Δ : ℂ) * Complex.I)‖ ≤ 2 := by
      intro n hn
      simp only [J, Finset.mem_Ioc] at hn
      have hnPos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn.1
      rw [norm_mul, norm_nat_cpow_mul_I hnPos Δ, mul_one, Complex.norm_real, Real.norm_eq_abs]
      let x : ℝ := (n : ℝ) / (N : ℝ)
      have hxLo : 1 / 2 ≤ x := by
        dsimp [x]
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hNPos]
        have hNat : N ≤ 2 * n := by omega
        have hCast : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hNat
        linarith
      have hxHi : x ≤ 5 / 2 := by
        dsimp [x]
        rw [div_le_div_iff₀ hNPos (by norm_num : (0 : ℝ) < 2)]
        have hNat : 2 * n ≤ 5 * N := by omega
        have hCast : 2 * (n : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast hNat
        linarith
      have hProdLe1 : (x - 1 / 2) * (5 / 2 - x) ≤ 1 := by
        have hId : (x - 1 / 2) * (5 / 2 - x) = 1 - (x - 3 / 2) ^ (2 : ℕ) := by ring
        nlinarith [sq_nonneg (x - 3 / 2)]
      have hProdNN : 0 ≤ (x - 1 / 2) * (5 / 2 - x) := mul_nonneg (by linarith) (by linarith)
      have hwNN : 0 ≤ w x := by dsimp [w]; positivity
      have hwLe2 : w x ≤ 2 := by
        have hEq : w x = (16 / 9 : ℝ) * ((x - 1 / 2) * (5 / 2 - x)) ^ (2 : ℕ) := by dsimp [w]; ring
        have hSqLe1 : ((x - 1 / 2) * (5 / 2 - x)) ^ (2 : ℕ) ≤ 1 := by
          have := pow_le_pow_left₀ hProdNN hProdLe1 2; simpa using this
        rw [hEq]; nlinarith
      rw [abs_of_nonneg hwNN]
      exact hwLe2
    have hCardLe3N : (J.card : ℝ) ≤ 3 * (N : ℝ) := by
      have hNatCard : J.card = (5 * N) / 2 - N / 2 := Nat.card_Ioc _ _
      have hNatLe : (5 * N) / 2 - N / 2 ≤ 3 * N := by omega
      rw [hNatCard]
      exact_mod_cast hNatLe
    have hSumLe6N :
        ‖∑ n ∈ J, ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ ((Δ : ℂ) * Complex.I)‖ ≤
          6 * (N : ℝ) := by
      calc
        ‖∑ n ∈ J, ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ ((Δ : ℂ) * Complex.I)‖
          ≤ ∑ n ∈ J, ‖((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ ((Δ : ℂ) * Complex.I)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ J, (2 : ℝ) := Finset.sum_le_sum hTermLe2
        _ = (J.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * (N : ℝ)) * 2 := mul_le_mul_of_nonneg_right hCardLe3N (by norm_num)
        _ = 6 * (N : ℝ) := by ring
    have hΔSqPos : 0 < Δ ^ (2 : ℕ) := sq_pos_of_ne_zero hΔNe
    have hΔSqLe4 : Δ ^ (2 : ℕ) ≤ 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg Δ) hΔLe2 2
      rw [sq_abs] at h; linarith
    have h6Le24Div : 6 * (N : ℝ) ≤ (24 * (N : ℝ)) / Δ ^ (2 : ℕ) := by
      rw [le_div_iff₀ hΔSqPos]
      nlinarith
    exact hSumLe6N.trans h6Le24Div
  · intro N n Δ hN2 hnLo hnHi hSubNyq
    have hNPos : (0 : ℝ) < (N : ℝ) := by positivity
    have hnPosNat : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hnLo
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPosNat
    have hn1PosNat : 0 < n + 1 := Nat.succ_pos n
    have hn1Pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn1PosNat
    have hnNeC : (n : ℂ) ≠ 0 := by exact_mod_cast hnPosNat.ne'
    have hn1NeC : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn1PosNat.ne'
    let L : ℝ := Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))
    have hFactorCpow :
        ((n + 1 : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I) - (n : ℂ) ^ ((Δ : ℂ) * Complex.I) =
          (n : ℂ) ^ ((Δ : ℂ) * Complex.I) * (Complex.exp (((Δ * L : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hn1NeC, Complex.cpow_def_of_ne_zero hnNeC,
        ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hn1Pos.le, ← Complex.ofReal_log hnPos.le, ← Complex.exp_add]
      congr 1
      have hL : L = Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
        Real.log_div hn1Pos.ne' hnPos.ne'
      rw [hL]; push_cast; ring
    rw [hFactorCpow, norm_mul, norm_nat_cpow_mul_I hnPosNat Δ, one_mul]
    have hLLower : 1 / (3 * (N : ℝ)) ≤ L := by
      let y : ℝ := ((n + 1 : ℕ) : ℝ) / (n : ℝ)
      have hyPos : 0 < y := div_pos hn1Pos hnPos
      have hLogGe : 1 - y⁻¹ ≤ Real.log y := by
        have hExp := Real.add_one_le_exp (-Real.log y)
        rw [Real.exp_neg, Real.exp_log hyPos] at hExp; linarith
      have hInvEq : 1 - y⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
        dsimp [y]
        rw [inv_div, one_sub_div hn1Pos.ne']
        push_cast; ring
      have hn1Le3N : ((n + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hnHi
      calc
        1 / (3 * (N : ℝ)) ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le hn1Pos hn1Le3N
        _ = 1 - y⁻¹ := hInvEq.symm
        _ ≤ L := hLogGe
    have hLUpper : L ≤ 2 / (N : ℝ) := by
      have hEq1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
        push_cast; rw [add_div, div_self hnPos.ne']
      have hLogLe : L ≤ 1 / (n : ℝ) := by
        dsimp [L]
        rw [hEq1]
        have hExp : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (n : ℝ))]
        have hPos1 : 0 < 1 + 1 / (n : ℝ) := by positivity
        have hLogMono := Real.log_le_log hPos1 hExp
        rwa [Real.log_exp] at hLogMono
      have hNLe2n : (N : ℝ) ≤ 2 * (n : ℝ) := by
        have hNat : N ≤ 2 * n := by omega
        exact_mod_cast hNat
      have h1nLe2N : 1 / (n : ℝ) ≤ 2 / (N : ℝ) := by
        rw [div_le_div_iff₀ hnPos hNPos]; linarith
      exact hLogLe.trans h1nLe2N
    have hLPoss : 0 ≤ L := le_trans (by positivity) hLLower
    have hPhaseLePi : |Δ * L| ≤ Real.pi := by
      rw [abs_mul, abs_of_nonneg hLPoss]
      calc
        |Δ| * L ≤ ((Real.pi / 2) * (N : ℝ)) * (2 / (N : ℝ)) :=
          mul_le_mul hSubNyq hLUpper hLPoss (by positivity)
        _ = Real.pi := by field_simp [hNPos.ne']
    calc
      (2 / (3 * Real.pi)) * (|Δ| / (N : ℝ))
        = (2 / Real.pi) * (|Δ| * (1 / (3 * (N : ℝ)))) := by ring
      _ ≤ (2 / Real.pi) * (|Δ| * L) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hLLower (abs_nonneg Δ)
      _ = (2 / Real.pi) * |Δ * L| := by rw [abs_mul, abs_of_nonneg hLPoss]
      _ ≤ ‖Complex.exp (((Δ * L : ℝ) : ℂ) * Complex.I) - 1‖ :=
          jordan_chord_lower_bound hPhaseLePi
