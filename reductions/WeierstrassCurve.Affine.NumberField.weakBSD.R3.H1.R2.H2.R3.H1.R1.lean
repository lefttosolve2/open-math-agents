import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3
import Mathlib

-- Reduction of R3_H1_R2_H2_R3_H1 to R1
-- Credit: @LiJiaHua1024

/-!
# Abscissa of absolute convergence below 2 from Hasse-Weil and divisor bounds

Reduces `LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction) < 2` to:
1. `H1`: a Hasse-Weil divisor-weighted coefficient bound `‖a_n‖ ≤ C * n^(1/2) * d(n)^k`.
2. `H2`: the classical divisor growth bound `d(n) ≤ D * n^ε` for every `ε > 0`.

Combining `H1` and `H2` at `ε = (4 * (k + 1))⁻¹` yields `‖a_n‖ ≤ C * D^k * n^(3/4)`, giving
absolute convergence at `s = 15/8 < 2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3_H1_R1

/-- Hasse-Weil divisor-weighted coefficient bound for the L-series of `E`. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 →
      ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) * ((Nat.divisors n).card : ℝ) ^ k

/-- Classical divisor-function growth bound `d(n) ≪_ε n^ε`. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, n ≠ 0 →
      ((Nat.divisors n).card : ℝ) ≤ D * (n : ℝ) ^ ε

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3.H1 := by
  intro hhasse hdiv K _ _ _ E _ F _ _ _
  obtain ⟨C, k, hC, hbound⟩ := hhasse K E
  have hε : (0 : ℝ) < (4 * ((k : ℝ) + 1))⁻¹ := by positivity
  obtain ⟨D, hD, hd⟩ := hdiv (4 * ((k : ℝ) + 1))⁻¹ hε
  have hsum : LSeriesSummable ((↑) ∘ E.LFunction : ℕ → ℂ) ((15 / 8 : ℝ) : ℂ) := by
    apply LSeriesSummable_of_le_const_mul_rpow (x := (7 / 4 : ℝ))
      (by simp only [Complex.ofReal_re]; norm_num)
    refine ⟨C * D ^ k, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.«one_le_iff_ne_zero».mpr hn
    have hdk : ((Nat.divisors n).card : ℝ) ^ k ≤
        D ^ k * (n : ℝ) ^ ((4 * ((k : ℝ) + 1))⁻¹ * (k : ℝ)) := by
      calc ((Nat.divisors n).card : ℝ) ^ k
          ≤ (D * (n : ℝ) ^ (4 * ((k : ℝ) + 1))⁻¹) ^ k :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hd n hn) k
        _ = D ^ k * ((n : ℝ) ^ (4 * ((k : ℝ) + 1))⁻¹) ^ k := mul_pow _ _ _
        _ = D ^ k * (n : ℝ) ^ ((4 * ((k : ℝ) + 1))⁻¹ * (k : ℝ)) := by
            rw [← Real.rpow_mul_natCast hn_pos.le]
    have hexp : (1 / 2 : ℝ) + (4 * ((k : ℝ) + 1))⁻¹ * (k : ℝ) ≤ (7 / 4 : ℝ) - 1 := by
      have hden : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
      have hk1 : (4 * ((k : ℝ) + 1))⁻¹ * (k : ℝ) ≤ 1 / 4 := by
        rw [inv_mul_eq_div, div_le_iff₀ hden]
        linarith
      linarith
    have hmain : ‖(E.LFunction n : ℂ)‖ ≤ C * D ^ k * (n : ℝ) ^ ((7 / 4 : ℝ) - 1) := by
      calc ‖(E.LFunction n : ℂ)‖
          ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) * ((Nat.divisors n).card : ℝ) ^ k := hbound n hn
        _ ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) *
              (D ^ k * (n : ℝ) ^ ((4 * ((k : ℝ) + 1))⁻¹ * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hdk (by positivity)
        _ = C * D ^ k * ((n : ℝ) ^ (1 / 2 : ℝ) *
              (n : ℝ) ^ ((4 * ((k : ℝ) + 1))⁻¹ * (k : ℝ))) := by ring
        _ = C * D ^ k *
              (n : ℝ) ^ ((1 / 2 : ℝ) + (4 * ((k : ℝ) + 1))⁻¹ * (k : ℝ)) := by
            rw [← Real.rpow_add hn_pos]
        _ ≤ C * D ^ k * (n : ℝ) ^ ((7 / 4 : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hn1 hexp) (by positivity)
    exact hmain
  exact hsum.abscissaOfAbsConv_le.trans_lt (by simp only [Complex.ofReal_re]; norm_num)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3_H1_R1
