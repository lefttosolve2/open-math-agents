import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H4.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R2.H4.

/-! Reduces the parity-compatible weighted tail-moment upper bound (`H4`) to
pure L-function nonvanishing and analytic-order bounds independent of the
conductor `N` and Mellin pair `P`:
- `H1` (rank 0): `L 1 ≠ 0` when `Module.finrank ℤ E.Point = 0`.
- `H2` (rank 1): `deriv L 1 ≠ 0` when `Module.finrank ℤ E.Point = 1`; the
  functional equation `P.ε = -1` forces `L 1 = 0`, so `deriv P.Λ 1 = C 1 * deriv L 1`.
- `H3` (rank ≥ 2): `analyticOrderAt L 1 ≤ Module.finrank ℤ E.Point`.

In all three regimes, a nonzero central derivative `iteratedDeriv k P.Λ 1 ≠ 0`
with `k ≤ r` automatically has parity `(-1)^k = (-1)^r`, folds at `t = 1` via
`central_derivative_eq_tail_logMoment`, strips the vanishing imaginary part of
`P.f`, and yields the single-term witness `m = 1, n 0 = k, c 0 = 1`. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H4_R1

open MeasureTheory Set
open scoped BigOperators

private theorem completed_reflection {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hSelf : P.g = P.f) (s : ℂ) :
    P.Λ (2 - s) = P.ε * P.Λ s := by
  have h := P.functional_equation s
  rw [hk, hP.symm_Λ_eq, hSelf, ← hP.Λ_eq] at h
  simpa only [Complex.ofReal_ofNat, smul_eq_mul] using h

private theorem tail_moment_witness_of_iteratedDeriv_ne_zero {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f)
    (hReal : ∀ t : ℝ, 0 < t → (P.f t).im = 0)
    {r k : ℕ} (hε : P.ε = (-1 : ℂ) ^ r) (hkr : k ≤ r)
    (hNZ : iteratedDeriv k P.Λ 1 ≠ 0) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (c : Fin m → ℝ),
      (∀ i, n i ≤ r + 1) ∧
      (∀ i, (-1 : ℂ) ^ n i = (-1 : ℂ) ^ r) ∧
      (∫ t in Ioi (1 : ℝ), ∑ i, c i * (Real.log t ^ n i * (P.f t).re)) ≠ 0 := by
  have hRefl := completed_reflection hP hk hSelf
  have hPar : (-1 : ℂ) ^ k = (-1 : ℂ) ^ r := by
    rw [← hε]
    exact OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.root_number_eq_sign_of_nonzero_central_derivative
      hRefl hNZ
  have hTail : (∫ t in Ioi (1 : ℝ), Real.log t ^ k • P.f t) ≠ 0 := by
    intro h0
    apply hNZ
    rw [OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.central_derivative_eq_tail_logMoment
      hP hk hSelf k, h0, mul_zero]
  have hEq : (∫ t in Ioi (1 : ℝ), Real.log t ^ k • P.f t) =
      ((∫ t in Ioi (1 : ℝ), Real.log t ^ k * (P.f t).re : ℝ) : ℂ) := by
    trans (∫ t in Ioi (1 : ℝ), ((Real.log t ^ k * (P.f t).re : ℝ) : ℂ))
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hft : P.f t = ((P.f t).re : ℂ) := by
        apply Complex.ext
        · simp
        · simp [hReal t ht0]
      dsimp only
      rw [hft, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
    · exact integral_ofReal
  have hRealNZ : (∫ t in Ioi (1 : ℝ), Real.log t ^ k * (P.f t).re) ≠ 0 := by
    intro h0
    apply hTail
    rw [hEq, h0, Complex.ofReal_zero]
  refine ⟨1, fun _ ↦ k, fun _ ↦ 1, fun _ ↦ Nat.le_succ_of_le hkr, fun _ ↦ hPar, ?_⟩
  simpa using hRealNZ

private theorem exists_nonzero_iteratedDeriv_of_analyticOrderAt_le
    {E : WeierstrassCurve.Affine ℚ} [E.IsElliptic] {N : ℕ} {L : ℂ → ℂ} {P : WeakFEPair ℂ}
    (hL : HasseWeil.HasAnalyticContinuation E L)
    (hComplete : P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
      (Complex.Gammaℂ s / 2)) * L)
    {r : ℕ} (hOrd : analyticOrderAt L 1 ≤ (r : ℕ∞)) :
    ∃ k ≤ r, iteratedDeriv k P.Λ 1 ≠ 0 := by
  let C : ℂ → ℂ := fun s ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2)
  have hC : AnalyticAt ℂ C 1 :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_analyticAt_one N
  have hC1 : C 1 ≠ 0 :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_one_ne_zero N
  have hΛ : AnalyticAt ℂ P.Λ 1 := hComplete ▸ hC.mul (hL.1 1)
  have hOrderEq : analyticOrderAt P.Λ 1 = analyticOrderAt L 1 := by
    rw [hComplete, analyticOrderAt_mul hC (hL.1 1), hC.analyticOrderAt_eq_zero.mpr hC1, zero_add]
  have hLe : analyticOrderAt P.Λ 1 ≤ (r : ℕ∞) := hOrderEq.trans_le hOrd
  have hNeTop : analyticOrderAt P.Λ 1 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hLe
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hNeTop
  have hkr : k ≤ r := Nat.cast_le.mp (hk.trans_le hLe)
  have hNZ : iteratedDeriv k P.Λ 1 ≠ 0 :=
    ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hΛ).mp hk.symm).2
  exact ⟨k, hkr, hNZ⟩

/-- Rank-zero central nonvanishing: `L(E, 1) ≠ 0` when `rank E(ℚ) = 0`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    L 1 ≠ 0

/-- Rank-one central derivative nonvanishing: `L'(E, 1) ≠ 0` when `rank E(ℚ) = 1`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    Module.finrank ℤ E.Point = 1 →
    deriv L 1 ≠ 0

/-- Higher-rank analytic order upper bound: `ord_{s=1} L(E, s) ≤ rank E(ℚ)` for `rank ≥ 2`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    analyticOrderAt L 1 ≤ Module.finrank ℤ E.Point

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H4 := by
  intro h1 h2 h3 E hE N L P _ hL hP hk hSelf hComplete hReal hε
  let C : ℂ → ℂ := fun s ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2)
  have hC : AnalyticAt ℂ C 1 :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_analyticAt_one N
  have hC1 : C 1 ≠ 0 :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_one_ne_zero N
  rcases Nat.lt_trichotomy (Module.finrank ℤ E.Point) 1 with hr0 | hr1 | hr2
  · have hr : Module.finrank ℤ E.Point = 0 := Nat.lt_one_iff.mp hr0
    have hL1 : L 1 ≠ 0 := h1 E L hL hr
    have hNZ : iteratedDeriv 0 P.Λ 1 ≠ 0 := by
      rw [iteratedDeriv_zero, hComplete]
      exact mul_ne_zero hC1 hL1
    exact tail_moment_witness_of_iteratedDeriv_ne_zero hP hk hSelf hReal hε (Nat.zero_le _) hNZ
  · have hRefl := completed_reflection hP hk hSelf
    have hε1 : P.ε = -1 := by simpa [hr1] using hε
    have hΛ1 : P.Λ 1 = 0 := by
      have h0 := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.central_derivative_zero_of_root_number_mismatch
        hRefl (n := 0) (by rw [hε1]; norm_num)
      simpa only [iteratedDeriv_zero] using h0
    have hL1 : L 1 = 0 := by
      rw [hComplete] at hΛ1
      exact (mul_eq_zero.mp hΛ1).resolve_left hC1
    have hdL1 : deriv L 1 ≠ 0 := h2 E L hL hr1
    have hNZ : iteratedDeriv 1 P.Λ 1 ≠ 0 := by
      rw [iteratedDeriv_one, hComplete]
      change deriv (C * L) 1 ≠ 0
      rw [deriv_mul hC.differentiableAt (hL.1 1).differentiableAt, hL1, mul_zero, zero_add]
      exact mul_ne_zero hC1 hdL1
    exact tail_moment_witness_of_iteratedDeriv_ne_zero hP hk hSelf hReal hε (by omega) hNZ
  · have hOrd : analyticOrderAt L 1 ≤ (Module.finrank ℤ E.Point : ℕ∞) := h3 E L hL hr2
    obtain ⟨k, hkr, hNZ⟩ := exists_nonzero_iteratedDeriv_of_analyticOrderAt_le hL hComplete hOrd
    exact tail_moment_witness_of_iteratedDeriv_ne_zero hP hk hSelf hReal hε hkr hNZ

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H4_R1
