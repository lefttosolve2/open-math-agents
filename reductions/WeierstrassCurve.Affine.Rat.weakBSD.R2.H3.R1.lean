import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H3.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R2.H3.
-- Credit: @MechaNuggan (note #509017) for the analytic-order characterization.

/-! Reduces the Mellin tail-moment orthogonality lower bound (`H3`) to pure
L-function vanishing and analytic-order lower bounds independent of the
conductor `N` and Mellin pair `P`:
- Ranks 0 and 1 are discharged unconditionally in `main`: no `n < r` has
  matching parity `(-1)^n = (-1)^r`.
- `H1` (rank 2): `L 1 = 0` when `Module.finrank ℤ E.Point = 2` (the only
  compatible exponent below 2 is `n = 0`).
- `H2` (rank 3): `deriv L 1 = 0` when `Module.finrank ℤ E.Point = 3` (the only
  compatible exponent below 3 is `n = 1`, and `P.ε = -1` forces `L 1 = 0`).
- `H3` (rank ≥ 4): `(Module.finrank ℤ E.Point : ℕ∞) ≤ analyticOrderAt L 1`. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1

open MeasureTheory Set

private theorem completed_reflection {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hSelf : P.g = P.f) (s : ℂ) :
    P.Λ (2 - s) = P.ε * P.Λ s := by
  have h := P.functional_equation s
  rw [hk, hP.symm_Λ_eq, hSelf, ← hP.Λ_eq] at h
  simpa only [Complex.ofReal_ofNat, smul_eq_mul] using h

private theorem tail_moment_eq_zero_of_iteratedDeriv_eq_zero {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f)
    {r n : ℕ} (hε : P.ε = (-1 : ℂ) ^ r) (hPar : (-1 : ℂ) ^ n = (-1 : ℂ) ^ r)
    (hZero : iteratedDeriv n P.Λ 1 = 0) :
    (∫ t in Ioi (1 : ℝ), Real.log t ^ n • P.f t) = 0 := by
  have hCompat : P.ε * (-1 : ℂ) ^ n = 1 := by
    rw [hε, hPar, ← mul_pow]
    norm_num
  have hM := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.central_derivative_eq_tail_logMoment
    hP hk hSelf n
  rw [hZero, hCompat, show (1 : ℂ) + 1 = 2 by norm_num] at hM
  exact (mul_eq_zero.mp hM.symm).resolve_left (by norm_num)

private theorem iteratedDeriv_eq_zero_of_le_analyticOrderAt_L
    {E : WeierstrassCurve.Affine ℚ} [E.IsElliptic] {N : ℕ} {L : ℂ → ℂ} {P : WeakFEPair ℂ}
    (hL : HasseWeil.HasAnalyticContinuation E L)
    (hComplete : P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L)
    {r n : ℕ} (hOrd : (r : ℕ∞) ≤ analyticOrderAt L 1) (hn : n < r) :
    iteratedDeriv n P.Λ 1 = 0 := by
  let C : ℂ → ℂ := fun s ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2)
  have hC : AnalyticAt ℂ C 1 :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_analyticAt_one N
  have hC1 : C 1 ≠ 0 :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_one_ne_zero N
  have hΛ : AnalyticAt ℂ P.Λ 1 := hComplete ▸ hC.mul (hL.1 1)
  have hOrderEq : analyticOrderAt P.Λ 1 = analyticOrderAt L 1 := by
    rw [hComplete, analyticOrderAt_mul hC (hL.1 1), hC.analyticOrderAt_eq_zero.mpr hC1, zero_add]
  have hLe : (r : ℕ∞) ≤ analyticOrderAt P.Λ 1 := hOrderEq ▸ hOrd
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΛ).mp hLe n hn

/-- Rank-two central vanishing: `L(E, 1) = 0` when `rank E(ℚ) = 2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    Module.finrank ℤ E.Point = 2 →
    L 1 = 0

/-- Rank-three first central derivative vanishing: `L'(E, 1) = 0` when `rank E(ℚ) = 3`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    Module.finrank ℤ E.Point = 3 →
    deriv L 1 = 0

/-- Higher-rank analytic order lower bound: `rank E(ℚ) ≤ ord_{s=1} L(E, s)` for `rank ≥ 4`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    4 ≤ Module.finrank ℤ E.Point →
    (Module.finrank ℤ E.Point : ℕ∞) ≤ analyticOrderAt L 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H3 := by
  intro h1 h2 h3 E hE N L P _ hL hP hk hSelf hComplete hε n hn hPar
  let C : ℂ → ℂ := fun s ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2)
  have hC : AnalyticAt ℂ C 1 :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_analyticAt_one N
  have hC1 : C 1 ≠ 0 :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_one_ne_zero N
  by_cases hr0 : Module.finrank ℤ E.Point = 0
  · omega
  by_cases hr1 : Module.finrank ℤ E.Point = 1
  · have hn0 : n = 0 := by omega
    rw [hn0, hr1] at hPar
    norm_num at hPar
  by_cases hr2 : Module.finrank ℤ E.Point = 2
  · have hn0 : n = 0 := by
      have hlt : n = 0 ∨ n = 1 := by omega
      rcases hlt with rfl | rfl
      · rfl
      · rw [hr2] at hPar; norm_num at hPar
    subst hn0
    have hL1 : L 1 = 0 := h1 E L hL hr2
    have hZero : iteratedDeriv 0 P.Λ 1 = 0 := by
      rw [iteratedDeriv_zero, hComplete]
      change C 1 * L 1 = 0
      rw [hL1, mul_zero]
    exact tail_moment_eq_zero_of_iteratedDeriv_eq_zero hP hk hSelf hε hPar hZero
  by_cases hr3 : Module.finrank ℤ E.Point = 3
  · have hn1 : n = 1 := by
      have hlt : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hlt with rfl | rfl | rfl
      · rw [hr3] at hPar; norm_num at hPar
      · rfl
      · rw [hr3] at hPar; norm_num at hPar
    subst hn1
    have hRefl := completed_reflection hP hk hSelf
    have hε3 : P.ε = -1 := by rw [hε, hr3]; norm_num
    have hΛ1 : P.Λ 1 = 0 := by
      have h0 := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.central_derivative_zero_of_root_number_mismatch
        hRefl (n := 0) (by rw [hε3]; norm_num)
      simpa only [iteratedDeriv_zero] using h0
    have hL1 : L 1 = 0 := by
      rw [hComplete] at hΛ1
      exact (mul_eq_zero.mp hΛ1).resolve_left hC1
    have hdL1 : deriv L 1 = 0 := h2 E L hL hr3
    have hZero : iteratedDeriv 1 P.Λ 1 = 0 := by
      rw [iteratedDeriv_one, hComplete]
      change deriv (C * L) 1 = 0
      rw [deriv_mul hC.differentiableAt (hL.1 1).differentiableAt, hL1, hdL1, mul_zero, mul_zero,
        add_zero]
    exact tail_moment_eq_zero_of_iteratedDeriv_eq_zero hP hk hSelf hε hPar hZero
  have hr4 : 4 ≤ Module.finrank ℤ E.Point := by omega
  have hOrd : (Module.finrank ℤ E.Point : ℕ∞) ≤ analyticOrderAt L 1 := h3 E L hL hr4
  exact tail_moment_eq_zero_of_iteratedDeriv_eq_zero hP hk hSelf hε hPar
    (iteratedDeriv_eq_zero_of_le_analyticOrderAt_L hL hComplete hOrd hn)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1
