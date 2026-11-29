import OMAStatements.S_oeis_a007549
import Mathlib

namespace OMA.A007549Proof

open PowerSeries OMA.S_oeis_a007549

theorem expSeries_eq : expSeries = PowerSeries.exp ℚ := by
  ext n
  simp [expSeries, PowerSeries.coeff_exp]

theorem derivative_expSeries : derivative ℚ expSeries = expSeries := by
  rw [expSeries_eq]
  exact PowerSeries.derivative_exp ℚ

theorem constantCoeff_expSeries : constantCoeff expSeries = 1 := by
  rw [expSeries_eq]
  exact PowerSeries.constantCoeff_exp

/-- Substituting a series with zero constant term keeps the constant coefficient. -/
theorem constantCoeff_subst_eq {u : PowerSeries ℚ} (hu0 : constantCoeff u = 0)
    (G : PowerSeries ℚ) : constantCoeff (G.subst u : PowerSeries ℚ) = constantCoeff G := by
  have hu : HasSubst u := HasSubst.of_constantCoeff_zero' hu0
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hu, finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hu0, zero_pow hd, smul_zero]

theorem subst_one_eq {u : PowerSeries ℚ} (hu : HasSubst u) :
    ((1 : PowerSeries ℚ).subst u : PowerSeries ℚ) = 1 := by
  have h := map_one (substAlgHom (R := ℚ) hu)
  rw [coe_substAlgHom] at h
  exact h

theorem subst_mul_eq {u : PowerSeries ℚ} (hu : HasSubst u) (G H : PowerSeries ℚ) :
    ((G * H).subst u : PowerSeries ℚ) = (G.subst u : PowerSeries ℚ) * (H.subst u : PowerSeries ℚ) :=
  subst_mul hu G H

theorem subst_add_eq {u : PowerSeries ℚ} (hu : HasSubst u) (G H : PowerSeries ℚ) :
    ((G + H).subst u : PowerSeries ℚ) = (G.subst u : PowerSeries ℚ) + (H.subst u : PowerSeries ℚ) :=
  subst_add hu G H

theorem subst_X_eq {u : PowerSeries ℚ} (hu : HasSubst u) :
    ((X : PowerSeries ℚ).subst u : PowerSeries ℚ) = u :=
  subst_X hu

theorem derivative_subst_eq {u : PowerSeries ℚ} (hu : HasSubst u) (G : PowerSeries ℚ) :
    derivative ℚ (G.subst u : PowerSeries ℚ) =
      (((derivative ℚ G).subst u : PowerSeries ℚ)) * derivative ℚ u :=
  derivative_subst hu

/-- If `E' = g * E`, `F' = F * g` and both have constant term `1`, then `E = F`. -/
theorem eq_of_log_deriv {E F g : PowerSeries ℚ} (hE0 : constantCoeff E = 1)
    (hF0 : constantCoeff F = 1) (hE' : derivative ℚ E = g * E)
    (hF' : derivative ℚ F = F * g) : E = F := by
  have hFne : constantCoeff F ≠ 0 := by rw [hF0]; exact one_ne_zero
  have hFinv : F * F⁻¹ = 1 := PowerSeries.mul_inv_cancel F hFne
  have hd : derivative ℚ (E * F⁻¹) = derivative ℚ 1 := by
    rw [Derivation.leibniz, derivative_inv', hE', hF', smul_eq_mul, smul_eq_mul, derivative_one]
    linear_combination (-(E * F⁻¹ * g)) * hFinv
  have h1 : E * F⁻¹ = 1 := by
    apply derivative.ext hd
    rw [map_mul, constantCoeff_inv, hE0, hF0, map_one]
    norm_num
  calc E = E * (F * F⁻¹) := by rw [hFinv, mul_one]
    _ = (E * F⁻¹) * F := by ring
    _ = F := by rw [h1, one_mul]

/-- With `u = E1 - 1` we have `E2 = exp(u)`, `u' = (exp * (1 + X))(u)`, hence the `m`-th
derivative of `E2` is `(balaD^[m] exp)(u)`. -/
theorem key (A E1 E2 : PowerSeries ℚ)
    (hE1 : constantCoeff E1 = 1)
    (hE1' : derivative ℚ E1 = derivative ℚ A * E1) (hE2 : constantCoeff E2 = 1)
    (hE2' : derivative ℚ E2 = derivative ℚ E1 * E2) (hA' : derivative ℚ A = E2) (m : ℕ) :
    (derivative ℚ)^[m] E2 = ((balaD^[m] expSeries).subst (E1 - 1) : PowerSeries ℚ) := by
  have hu0 : constantCoeff (E1 - 1) = 0 := by simp [hE1]
  have hu : HasSubst (E1 - 1) := HasSubst.of_constantCoeff_zero' hu0
  have hu' : derivative ℚ (E1 - 1) = derivative ℚ E1 := by simp
  have hF0 : constantCoeff (expSeries.subst (E1 - 1) : PowerSeries ℚ) = 1 := by
    rw [constantCoeff_subst_eq hu0, constantCoeff_expSeries]
  have hF' : derivative ℚ (expSeries.subst (E1 - 1) : PowerSeries ℚ) =
      (expSeries.subst (E1 - 1) : PowerSeries ℚ) * derivative ℚ E1 := by
    rw [derivative_subst_eq hu, derivative_expSeries, hu']
  have hEF : E2 = (expSeries.subst (E1 - 1) : PowerSeries ℚ) := eq_of_log_deriv hE2 hF0 hE2' hF'
  have huD : derivative ℚ (E1 - 1) = ((expSeries * (1 + X)).subst (E1 - 1) : PowerSeries ℚ) := by
    rw [hu', hE1', hA', subst_mul_eq hu, subst_add_eq hu, subst_X_eq hu, subst_one_eq hu, ← hEF]
    ring
  induction m with
  | zero => simpa using hEF
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_subst_eq hu,
      huD, ← subst_mul_eq hu]
    congr 1
    unfold balaD
    ring

theorem final (A E1 E2 : PowerSeries ℚ)
    (hE1 : constantCoeff E1 = 1)
    (hE1' : derivative ℚ E1 = derivative ℚ A * E1) (hE2 : constantCoeff E2 = 1)
    (hE2' : derivative ℚ E2 = derivative ℚ E1 * E2) (hA' : derivative ℚ A = E2) (m : ℕ) :
    (((m + 1).factorial : ℕ) : ℚ) * coeff (m + 1) A = constantCoeff (balaD^[m] expSeries) := by
  have hu0 : constantCoeff (E1 - 1) = 0 := by simp [hE1]
  have h := congrArg constantCoeff (key A E1 E2 hE1 hE1' hE2 hE2' hA' m)
  rw [constantCoeff_subst_eq hu0, constantCoeff_iterate_derivative, ← hA', coeff_derivative] at h
  rw [← h, Nat.factorial_succ]
  push_cast
  ring

end OMA.A007549Proof

open OMA.A007549Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a007549.main := by
  intro A E1 E2 _ hE1 hE1' hE2 hE2' hA' n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact final A E1 E2 hE1 hE1' hE2 hE2' hA' m
