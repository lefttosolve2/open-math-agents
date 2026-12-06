import OMAStatements.S_mo_230618
import Mathlib

/-!
# Proof for MathOverflow 230618

Proves `OMA.S_mo_230618.main`: for `extension e x = ((1 / 2) * (1 + ⟪x, x⟫_ℝ)) • e - ⟪e, x⟫_ℝ • x`,
1. `extension e` is smooth (`ContDiff ℝ ⊤`);
2. On the unit sphere `⟪x, x⟫_ℝ = 1`, `extension e x = e - ⟪e, x⟫_ℝ • x`;
3. The symmetric part of `fderiv ℝ (extension e) x` satisfies
   `⟪D(extension e)(x) u, v⟫_ℝ + ⟪u, D(extension e)(x) v⟫_ℝ = -2 * ⟪e, x⟫_ℝ * ⟪u, v⟫_ℝ`.
-/

namespace OMA.P_mo_230618

open scoped InnerProductSpace
open OMA.S_mo_230618

private lemma extension_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) : ContDiff ℝ ⊤ (extension e) := by
  have hnorm : ContDiff ℝ ⊤ (fun x : E => ⟪x, x⟫_ℝ) :=
    contDiff_id.inner ℝ contDiff_id
  have hlin : ContDiff ℝ ⊤ (fun x : E => ⟪e, x⟫_ℝ) :=
    contDiff_const.inner ℝ contDiff_id
  unfold extension
  exact ((contDiff_const.mul (contDiff_const.add hnorm)).smul contDiff_const).sub
    (hlin.smul contDiff_id)

private lemma extension_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e x : E) :
    HasFDerivAt (extension e)
      ((innerSL ℝ x).smulRight e - (innerSL ℝ e).smulRight x -
        ⟪e, x⟫_ℝ • ContinuousLinearMap.id ℝ E) x := by
  let L : E →L[ℝ] E :=
    (innerSL ℝ x).smulRight e - (innerSL ℝ e).smulRight x -
      ⟪e, x⟫_ℝ • ContinuousLinearMap.id ℝ E
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / ((3 / 2 : ℝ) * ‖e‖ + 1), by positivity, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hrem : extension e (x + h) - extension e x - L h =
      ((1 / 2 : ℝ) * ⟪h, h⟫_ℝ) • e - ⟪e, h⟫_ℝ • h := by
    have hL : L h = ⟪x, h⟫_ℝ • e - ⟪e, h⟫_ℝ • x - ⟪e, x⟫_ℝ • h := by
      rfl
    rw [hL]
    dsimp [extension]
    have hxx : ⟪x + h, x + h⟫_ℝ = ⟪x, x⟫_ℝ + 2 * ⟪x, h⟫_ℝ + ⟪h, h⟫_ℝ := by
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm h x]
      ring
    have hex : ⟪e, x + h⟫_ℝ = ⟪e, x⟫_ℝ + ⟪e, h⟫_ℝ := inner_add_right e x h
    rw [hxx, hex, add_smul, smul_add, smul_add]
    have hscal1 : ((1 / 2 : ℝ) * (1 + (⟪x, x⟫_ℝ + 2 * ⟪x, h⟫_ℝ + ⟪h, h⟫_ℝ))) • e =
        ((1 / 2 : ℝ) * (1 + ⟪x, x⟫_ℝ)) • e + ⟪x, h⟫_ℝ • e + ((1 / 2 : ℝ) * ⟪h, h⟫_ℝ) • e := by
      rw [← add_smul, ← add_smul]
      congr 1
      ring
    rw [hscal1]
    abel
  rw [hrem]
  have hle1 : ‖((1 / 2 : ℝ) * ⟪h, h⟫_ℝ) • e‖ ≤ (1 / 2 : ℝ) * ‖e‖ * ‖h‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq]
    linarith [mul_nonneg (norm_nonneg e) (mul_nonneg (norm_nonneg h) (norm_nonneg h))]
  have hle2 : ‖⟪e, h⟫_ℝ • h‖ ≤ ‖e‖ * ‖h‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |⟪e, h⟫_ℝ| * ‖h‖ ≤ (‖e‖ * ‖h‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm e h) (norm_nonneg h)
      _ = ‖e‖ * ‖h‖ * ‖h‖ := rfl
  have hbound : ‖((1 / 2 : ℝ) * ⟪h, h⟫_ℝ) • e - ⟪e, h⟫_ℝ • h‖ ≤
      ((3 / 2 : ℝ) * ‖e‖ + 1) * ‖h‖ * ‖h‖ := by
    have h1 := norm_sub_le (((1 / 2 : ℝ) * ⟪h, h⟫_ℝ) • e) (⟪e, h⟫_ℝ • h)
    have h2 : 0 ≤ ‖h‖ * ‖h‖ := mul_nonneg (norm_nonneg h) (norm_nonneg h)
    linarith
  have hprod : ((3 / 2 : ℝ) * ‖e‖ + 1) * ‖h‖ ≤ c := by
    have hden : (0 : ℝ) < (3 / 2 : ℝ) * ‖e‖ + 1 := by positivity
    calc
      ((3 / 2 : ℝ) * ‖e‖ + 1) * ‖h‖ ≤ ((3 / 2 : ℝ) * ‖e‖ + 1) * (c / ((3 / 2 : ℝ) * ‖e‖ + 1)) :=
        mul_le_mul_of_nonneg_left hh.le hden.le
      _ = c := mul_div_cancel₀ c hden.ne'
  exact hbound.trans (mul_le_mul_of_nonneg_right hprod (norm_nonneg h))

private lemma extension_fderiv_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e x u v : E) :
    ⟪fderiv ℝ (extension e) x u, v⟫_ℝ + ⟪u, fderiv ℝ (extension e) x v⟫_ℝ =
      -2 * ⟪e, x⟫_ℝ * ⟪u, v⟫_ℝ := by
  rw [(extension_hasFDerivAt e x).fderiv]
  change ⟪⟪x, u⟫_ℝ • e - ⟪e, u⟫_ℝ • x - ⟪e, x⟫_ℝ • u, v⟫_ℝ +
      ⟪u, ⟪x, v⟫_ℝ • e - ⟪e, v⟫_ℝ • x - ⟪e, x⟫_ℝ • v⟫_ℝ =
    -2 * ⟪e, x⟫_ℝ * ⟪u, v⟫_ℝ
  rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
    real_inner_comm x u, real_inner_comm u e, real_inner_comm u x]
  simp only [starRingEnd_apply, star_trivial]
  ring

private theorem proof_main : ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : E),
    ContDiff ℝ ⊤ (extension e) ∧
    (∀ x : E, ⟪x, x⟫_ℝ = 1 → extension e x = e - ⟪e, x⟫_ℝ • x) ∧
    ∀ x u v : E,
      ⟪fderiv ℝ (extension e) x u, v⟫_ℝ + ⟪u, fderiv ℝ (extension e) x v⟫_ℝ =
        -2 * ⟪e, x⟫_ℝ * ⟪u, v⟫_ℝ := by
  intro E _ _ e
  refine ⟨extension_contDiff e, ?_, extension_fderiv_symm e⟩
  intro x hx
  dsimp [extension]
  rw [hx]
  norm_num

end OMA.P_mo_230618

/-- Proves `OMA.S_mo_230618.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_230618.main :=
  OMA.P_mo_230618.proof_main
