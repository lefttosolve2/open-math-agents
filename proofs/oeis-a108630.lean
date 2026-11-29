import OMAStatements.S_oeis_a108630
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# Disproof of OEIS A108630 Conjecture

The stated recurrence in `OMA.S_oeis_a108630.main` fails at `n = 7`.
Using `S * S = R` and `constantCoeff S = 1`, we compute the first eight
coefficients of `S` and of the generating function `G = (1 + X - S) / (2 * (1 + X + X^2))`:
`a 1 = 1`, `a 2 = 1`, `a 3 = 2`, `a 4 = 6`, `a 5 = 17`, `a 6 = 54`, `a 7 = 178`.
At `n = 7`, the left-hand side of the conjectured recurrence is `6 * 178 = 1068`,
whereas the right-hand side is `3 * 54 + 24 * 17 + 42 * 6 + 33 * 2 + 12 * 1 + 0 * 1 = 900`.
-/

namespace OMA.S_oeis_a108630

open PowerSeries

private lemma constantCoeff_R_sub_one : constantCoeff (R - 1) = 0 := by
  simp [R]

private lemma hasSubst_R_sub_one : HasSubst (R - 1) :=
  HasSubst.of_constantCoeff_zero constantCoeff_R_sub_one

private lemma S_mul_S : S * S = R := by
  have hR1 := hasSubst_R_sub_one
  rw [S, ← subst_mul hR1, ← binomialSeries_add]
  have hhalf : (1 / 2 : ℚ) + (1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
  rw [hhalf, binomialSeries_nat, pow_one, ← coe_substAlgHom hR1, map_add, map_one,
    coe_substAlgHom, subst_X hR1]
  ring

private lemma coeff_zero_S : coeff 0 S = 1 := by
  have hR1 := hasSubst_R_sub_one
  have h0 : constantCoeff (R - 1) = 0 := constantCoeff_R_sub_one
  rw [coeff_zero_eq_constantCoeff, S]
  change MvPowerSeries.constantCoeff (subst (R - 1) (binomialSeries ℚ (1 / 2 : ℚ))) = 1
  rw [constantCoeff_subst hR1]
  rw [finsum_eq_single _ 0]
  · simp [binomialSeries_coeff]
  · intro d hd
    have hpow : MvPowerSeries.constantCoeff ((R - 1) ^ d) = 0 := by
      change constantCoeff ((R - 1) ^ d) = 0
      rw [map_pow, h0, zero_pow hd]
    rw [hpow, smul_zero]

private lemma coeff_R_val :
    coeff 0 R = 1 ∧ coeff 1 R = -2 ∧ coeff 2 R = -7 ∧ coeff 3 R = -8 ∧
    coeff 4 R = -4 ∧ coeff 5 R = 0 ∧ coeff 6 R = 0 ∧ coeff 7 R = 0 := by
  have hR : R = C 1 - C 2 * X - C 7 * X ^ 2 - C 8 * X ^ 3 - C 4 * X ^ 4 := by
    simp [R, map_ofNat]
  rw [hR]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [coeff_C_mul, coeff_X_pow]

private lemma coeff_S_vals :
    coeff 0 S = 1 ∧ coeff 1 S = -1 ∧ coeff 2 S = -4 ∧ coeff 3 S = -8 ∧
    coeff 4 S = -18 ∧ coeff 5 S = -50 ∧ coeff 6 S = -154 ∧ coeff 7 S = -498 := by
  have hR := coeff_R_val
  have h0 : coeff 0 S = 1 := coeff_zero_S
  have hmul : ∀ n, coeff n (S * S) = coeff n R := fun n => congrArg (coeff n) S_mul_S
  have h1 : coeff 1 S = -1 := by
    have e := hmul 1
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at e
    norm_num [h0, hR.2.1] at e
    linarith
  have h2 : coeff 2 S = -4 := by
    have e := hmul 2
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at e
    norm_num [h0, h1, hR.2.2.1] at e
    linarith
  have h3 : coeff 3 S = -8 := by
    have e := hmul 3
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at e
    norm_num [h0, h1, h2, hR.2.2.2.1] at e
    linarith
  have h4 : coeff 4 S = -18 := by
    have e := hmul 4
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at e
    norm_num [h0, h1, h2, h3, hR.2.2.2.2.1] at e
    linarith
  have h5 : coeff 5 S = -50 := by
    have e := hmul 5
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at e
    norm_num [h0, h1, h2, h3, h4, hR.2.2.2.2.2.1] at e
    linarith
  have h6 : coeff 6 S = -154 := by
    have e := hmul 6
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at e
    norm_num [h0, h1, h2, h3, h4, h5, hR.2.2.2.2.2.2.1] at e
    linarith
  have h7 : coeff 7 S = -498 := by
    have e := hmul 7
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at e
    norm_num [h0, h1, h2, h3, h4, h5, h6, hR.2.2.2.2.2.2.2] at e
    linarith
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private noncomputable def G : PowerSeries ℚ :=
  (1 + X - S) * (2 * (1 + X + X ^ 2) : PowerSeries ℚ)⁻¹

private lemma G_mul_denom : G * (2 * (1 + X + X ^ 2) : PowerSeries ℚ) = 1 + X - S := by
  have hu : constantCoeff (2 * (1 + X + X ^ 2) : PowerSeries ℚ) ≠ 0 := by
    simp [map_ofNat]
  rw [G, mul_assoc, PowerSeries.inv_mul_cancel _ hu, mul_one]

private lemma a_vals :
    a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 2 ∧
    a 4 = 6 ∧ a 5 = 17 ∧ a 6 = 54 ∧ a 7 = 178 := by
  have hS := coeff_S_vals
  have hD : ∀ n, coeff n (G * (2 * (1 + X + X ^ 2) : PowerSeries ℚ)) = coeff n (1 + X - S) :=
    fun n => congrArg (coeff n) G_mul_denom
  have hDc : ∀ n, coeff n (2 * (1 + X + X ^ 2) : PowerSeries ℚ) =
      if n = 0 then 2 else if n = 1 then 2 else if n = 2 then 2 else 0 := by
    intro n
    have : (2 * (1 + X + X ^ 2) : PowerSeries ℚ) = C 2 + C 2 * X + C 2 * X ^ 2 := by
      simp only [map_ofNat]
      ring
    rw [this]
    rcases n with _ | _ | _ | n <;> simp [coeff_C_mul, coeff_X_pow]
  have ha_eq : ∀ n, coeff n G = a n := fun _ => rfl
  have h0 : a 0 = 0 := by
    have e := hD 0
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hDc,
      ha_eq, map_sub, map_add, coeff_one, coeff_X] at e
    norm_num [hS.1] at e
    linarith
  have h1 : a 1 = 1 := by
    have e := hD 1
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hDc,
      ha_eq, map_sub, map_add, coeff_one, coeff_X] at e
    norm_num [hS.2.1, h0] at e
    linarith
  have h2 : a 2 = 1 := by
    have e := hD 2
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hDc,
      ha_eq, map_sub, map_add, coeff_one, coeff_X] at e
    norm_num [hS.2.2.1, h0, h1] at e
    linarith
  have h3 : a 3 = 2 := by
    have e := hD 3
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hDc,
      ha_eq, map_sub, map_add, coeff_one, coeff_X] at e
    norm_num [hS.2.2.2.1, h0, h1, h2] at e
    linarith
  have h4 : a 4 = 6 := by
    have e := hD 4
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hDc,
      ha_eq, map_sub, map_add, coeff_one, coeff_X] at e
    norm_num [hS.2.2.2.2.1, h0, h1, h2, h3] at e
    linarith
  have h5 : a 5 = 17 := by
    have e := hD 5
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hDc,
      ha_eq, map_sub, map_add, coeff_one, coeff_X] at e
    norm_num [hS.2.2.2.2.2.1, h0, h1, h2, h3, h4] at e
    linarith
  have h6 : a 6 = 54 := by
    have e := hD 6
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hDc,
      ha_eq, map_sub, map_add, coeff_one, coeff_X] at e
    norm_num [hS.2.2.2.2.2.2.1, h0, h1, h2, h3, h4, h5] at e
    linarith
  have h7 : a 7 = 178 := by
    have e := hD 7
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hDc,
      ha_eq, map_sub, map_add, coeff_one, coeff_X] at e
    norm_num [hS.2.2.2.2.2.2.2, h0, h1, h2, h3, h4, h5, h6] at e
    linarith
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

end OMA.S_oeis_a108630

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108630.main) := by
  intro h
  have h7 := h 7 (by omega)
  have ha := OMA.S_oeis_a108630.a_vals
  norm_num [ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2] at h7
