import OMAStatements.S_oeis_a338193
import Mathlib

namespace A338193
open PowerSeries Finset OMA.S_oeis_a338193

private noncomputable def eCoeff (g : PowerSeries ℚ) (n : ℕ) : ℚ := n.factorial * coeff n g

private lemma eCoeff_ext {g h : PowerSeries ℚ} (he : ∀ n, eCoeff g n = eCoeff h n) : g = h :=
  PowerSeries.ext fun n => mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) (he n)

private noncomputable def F (j : ℕ) : PowerSeries ℚ := mk fun m => (f j m : ℚ) / m.factorial
private noncomputable def R : PowerSeries ℚ := largeSchroderSeries.map (Nat.castRingHom ℚ)
private noncomputable def D : PowerSeries ℚ := 1 - X * R
private noncomputable def B : PowerSeries ℚ := F 0 * D

private lemma F_coeff (j m : ℕ) : eCoeff (F j) m = (f j m : ℚ) := by
  simp only [eCoeff, F, coeff_mk]
  exact mul_div_cancel₀ _ (by exact_mod_cast m.factorial_ne_zero)

private lemma R_eq : R = 1 + X * R + X * R ^ 2 := by
  simpa only [map_add, map_one, map_mul, map_X, map_pow, R] using
    congrArg (PowerSeries.map (Nat.castRingHom ℚ))
      largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq

private lemma row_eq (j : ℕ) : F (j + 1) = F j + X * (F (j + 1) + F (j + 2)) := by
  refine eCoeff_ext fun m => ?_
  cases m with
  | zero => simp [eCoeff, F, f]
  | succ m =>
    have hX : eCoeff (X * (F (j + 1) + F (j + 2))) (m + 1) = (m + 1 : ℚ) * (eCoeff (F (j + 1)) m + eCoeff (F (j + 2)) m) := by
      simp [eCoeff, Nat.factorial_succ, mul_add, mul_assoc]
    have hadd : eCoeff (F j + X * (F (j + 1) + F (j + 2))) (m + 1) =
        eCoeff (F j) (m + 1) + eCoeff (X * (F (j + 1) + F (j + 2))) (m + 1) := by
      simp [eCoeff, mul_add]
    rw [hadd, hX, F_coeff, F_coeff, F_coeff, F_coeff, f]; push_cast; ring

private lemma row_factor (j : ℕ) : F j = F 0 * R ^ j := by
  have h : ∀ m j, coeff m (F j) = coeff m (F 0 * R ^ j) := fun m => by
    induction m with
    | zero =>
      intro j
      have hR0 : constantCoeff R = 1 := by simp [R, ← coeff_zero_eq_constantCoeff, coeff_map]
      simp [coeff_zero_eq_constantCoeff, F, f, hR0]
    | succ m ih =>
      intro j
      induction j with
      | zero => simp
      | succ j hj =>
        have hF := congrArg (coeff (m + 1)) (row_eq j)
        have hG := congrArg (coeff (m + 1)) (show F 0 * R ^ (j + 1) = F 0 * R ^ j + X * (F 0 * R ^ (j + 1) + F 0 * R ^ (j + 2)) by
          rw [pow_succ, show j + 2 = (j + 1) + 1 by omega, pow_succ, pow_succ]; linear_combination F 0 * R ^ j * R_eq)
        simp only [map_add, coeff_succ_X_mul] at hF hG
        rw [hj, ih, ih] at hF; exact hF.trans hG.symm
  exact PowerSeries.ext fun m => h m j

private lemma B_deriv : derivative ℚ B = F 0 := by
  have hb : B = F 0 - X * F 1 := by rw [row_factor 1]; simp only [pow_one, B, D]; ring
  refine eCoeff_ext fun m => ?_
  have hd : eCoeff (derivative ℚ B) m = eCoeff B (m + 1) := by simp [eCoeff, coeff_derivative, Nat.factorial_succ]; ring
  have hsub : eCoeff (F 0 - X * F 1) (m + 1) = eCoeff (F 0) (m + 1) - (m + 1 : ℚ) * eCoeff (F 1) m := by
    simp [eCoeff, Nat.factorial_succ, mul_sub, mul_assoc]
  rw [hd, hb, hsub, F_coeff, F_coeff, F_coeff, f]; push_cast; ring

end A338193

open PowerSeries Finset A338193 in
theorem OMA.solution : type_of% @OMA.S_oeis_a338193.main := fun S hS hode n hn => by
  have hDq : D ^ 2 - (1 + X) * D + 2 * X = 0 := by dsimp [D]; linear_combination -X * R_eq
  have hD0 : constantCoeff D = 1 := by simp [D]
  have hlin : D * derivative ℚ S = S := by
    have hz : (D * derivative ℚ S - S) * (2 * X * D * derivative ℚ S - D ^ 2 * S) = 0 := by
      linear_combination -D ^ 2 * hode - D * S * derivative ℚ S * hDq
    have hn0 : 2 * X * D * derivative ℚ S - D ^ 2 * S ≠ 0 := fun he => by
      have hc := congrArg constantCoeff he; simp [hD0, hS] at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn0)
  have hDinv : D⁻¹ * D = 1 := PowerSeries.inv_mul_cancel D (by simp [hD0])
  have heS : derivative ℚ S = D⁻¹ * S := by conv_rhs => rw [← hlin, ← mul_assoc, hDinv, one_mul]
  have heB : derivative ℚ B = D⁻¹ * B := by
    have hBlin : D * derivative ℚ B = B := by rw [B_deriv]; simp only [B]; ring
    conv_rhs => rw [← hBlin, ← mul_assoc, hDinv, one_mul]
  have hSB : S = B := PowerSeries.ext fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero => simpa [coeff_zero_eq_constantCoeff, B, F, OMA.S_oeis_a338193.f, hD0] using hS
      | succ m =>
        have hs : coeff m (D⁻¹ * S) = coeff m (D⁻¹ * B) := by
          rw [coeff_mul, coeff_mul]
          exact sum_congr rfl fun ij hij => by
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; rw [ih ij.2 (by omega)]
        have hS' := congrArg (coeff m) heS; have hB' := congrArg (coeff m) heB
        rw [coeff_derivative] at hS' hB'
        exact mul_right_cancel₀ (by positivity : (m : ℚ) + 1 ≠ 0) (hS'.trans (hs.trans hB'.symm))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hd : eCoeff (derivative ℚ B) m = eCoeff B (m + 1) := by simp [eCoeff, coeff_derivative, Nat.factorial_succ]; ring
  rw [hSB, mul_comm, show ((m + 1).factorial : ℚ) * coeff (m + 1) B = eCoeff B (m + 1) from rfl,
    ← hd, B_deriv, F_coeff]; rfl
