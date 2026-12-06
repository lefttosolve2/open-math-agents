import OMAStatements.S_mo_412745
import Mathlib

/-!
# Proof for mo-412745: Non-uniqueness up to affine scaling for radial solutions in dimension four

We exhibit an explicit smooth, even potential `f (r) = -3 / (1 + r^2)^2` and two positive,
even `C^2` radial solutions to `-u'' - (3/r) u' + f u = u^3` (with `-4 u''(0) + f(0) u(0) = u(0)^3`):
- `u (r) = (Real.sqrt (1 + r^2))⁻¹`,
- `g (r) = Real.sqrt 5 / (1 + r^2)`.
We rule out `u r = a * g (b * r + t)` for all `r` by squaring to the polynomial identity
`(1 + (b * r + t)^2)^2 - 5 * a^2 * (1 + r^2) = 0`, taking the fourth finite difference at
`r ∈ {-2, -1, 0, 1, 2}` to force `b = 0`, and comparing `r = 0, 1` to obtain a contradiction.
-/

namespace OMA.P_mo_412745

open OMA.S_mo_412745

private noncomputable def fPot (r : ℝ) : ℝ := -3 / (1 + r ^ 2) ^ 2

private noncomputable def uSol (r : ℝ) : ℝ := (Real.sqrt (1 + r ^ 2))⁻¹

private noncomputable def gSol (r : ℝ) : ℝ := Real.sqrt 5 / (1 + r ^ 2)

private lemma fPot_contDiff : ContDiff ℝ 2 fPot := by
  unfold fPot
  exact contDiff_const.div ((contDiff_const.add (contDiff_id.pow 2)).pow 2)
    (fun r => by positivity)

private lemma fPot_even : Function.Even fPot := by
  intro r
  simp [fPot]

private lemma quad_hasDerivAt (r : ℝ) :
    HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
  refine ((hasDerivAt_pow 2 r).const_add (1 : ℝ)).congr_deriv ?_
  ring

private lemma uSol_hasDerivAt (r : ℝ) :
    HasDerivAt uSol (-r / ((1 + r ^ 2) * Real.sqrt (1 + r ^ 2))) r := by
  have h2 :
      HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2))
        ((2 * r) / (2 * Real.sqrt (1 + r ^ 2))) r :=
    (quad_hasDerivAt r).sqrt (by positivity)
  have h3 := h2.inv (by positivity : Real.sqrt (1 + r ^ 2) ≠ 0)
  refine h3.congr_deriv ?_
  have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hs_ne : Real.sqrt (1 + r ^ 2) ≠ 0 := by positivity
  have hden_ne : 1 + r ^ 2 ≠ 0 := by positivity
  field_simp [hs_ne, hden_ne]
  rw [hsq]

private lemma uSol_deriv_eq :
    deriv uSol = fun r : ℝ => -r / ((1 + r ^ 2) * Real.sqrt (1 + r ^ 2)) :=
  funext (fun r => (uSol_hasDerivAt r).deriv)

private lemma uSol_second_hasDerivAt (r : ℝ) :
    HasDerivAt (fun x : ℝ => -x / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)))
      ((2 * r ^ 2 - 1) / ((1 + r ^ 2) ^ 2 * Real.sqrt (1 + r ^ 2))) r := by
  have hnum : HasDerivAt (fun x : ℝ => -x) (-1) r := (hasDerivAt_id r).neg
  have hq := quad_hasDerivAt r
  have hsqrt :
      HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2))
        ((2 * r) / (2 * Real.sqrt (1 + r ^ 2))) r :=
    hq.sqrt (by positivity)
  have hden :
      HasDerivAt (fun x : ℝ => (1 + x ^ 2) * Real.sqrt (1 + x ^ 2))
        ((2 * r) * Real.sqrt (1 + r ^ 2) +
          (1 + r ^ 2) * ((2 * r) / (2 * Real.sqrt (1 + r ^ 2)))) r :=
    hq.mul hsqrt
  have hdiv := hnum.div hden (by positivity : (1 + r ^ 2) * Real.sqrt (1 + r ^ 2) ≠ 0)
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hs_ne : Real.sqrt (1 + r ^ 2) ≠ 0 := by positivity
  have hden_ne : 1 + r ^ 2 ≠ 0 := by positivity
  field_simp [hs_ne, hden_ne]
  rw [hsq]
  ring

private lemma uSol_radial : RadialSolution fPot uSol := by
  have hcont : ContDiff ℝ 2 uSol :=
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt (fun r => by positivity)).inv
      (fun r => by positivity)
  have heven : Function.Even uSol := by
    intro r
    simp [uSol]
  have hpos : ∀ r, 0 < uSol r := fun r => by unfold uSol; positivity
  refine ⟨hcont, heven, hpos, ?_, ?_⟩
  · intro r hr
    rw [uSol_deriv_eq, (uSol_second_hasDerivAt r).deriv]
    dsimp [fPot, uSol]
    have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
    have hsq3 : Real.sqrt (1 + r ^ 2) ^ 3 = (1 + r ^ 2) * Real.sqrt (1 + r ^ 2) := by
      rw [pow_succ, hsq]
    have hs_ne : Real.sqrt (1 + r ^ 2) ≠ 0 := by positivity
    have hden_ne : 1 + r ^ 2 ≠ 0 := by positivity
    rw [inv_pow, hsq3]
    field_simp [hr.ne', hs_ne, hden_ne]
    ring
  · rw [uSol_deriv_eq, (uSol_second_hasDerivAt 0).deriv]
    dsimp [fPot, uSol]
    norm_num

private lemma gSol_hasDerivAt (r : ℝ) :
    HasDerivAt gSol (-2 * Real.sqrt 5 * r / (1 + r ^ 2) ^ 2) r := by
  have hdiv :=
    (hasDerivAt_const r (Real.sqrt 5)).div (quad_hasDerivAt r) (by positivity : 1 + r ^ 2 ≠ 0)
  refine hdiv.congr_deriv ?_
  have hden_ne : 1 + r ^ 2 ≠ 0 := by positivity
  field_simp [hden_ne]
  ring

private lemma gSol_deriv_eq :
    deriv gSol = fun r : ℝ => -2 * Real.sqrt 5 * r / (1 + r ^ 2) ^ 2 :=
  funext (fun r => (gSol_hasDerivAt r).deriv)

private lemma gSol_second_hasDerivAt (r : ℝ) :
    HasDerivAt (fun x : ℝ => -2 * Real.sqrt 5 * x / (1 + x ^ 2) ^ 2)
      (Real.sqrt 5 * (6 * r ^ 2 - 2) / (1 + r ^ 2) ^ 3) r := by
  have hnum : HasDerivAt (fun x : ℝ => -2 * Real.sqrt 5 * x) (-2 * Real.sqrt 5) r := by
    simpa using (hasDerivAt_id r).const_mul (-2 * Real.sqrt 5)
  have hden : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ 2) (2 * (1 + r ^ 2) ^ 1 * (2 * r)) r :=
    (quad_hasDerivAt r).pow 2
  have hdiv := hnum.div hden (by positivity : (1 + r ^ 2) ^ 2 ≠ 0)
  refine hdiv.congr_deriv ?_
  have hden_ne : 1 + r ^ 2 ≠ 0 := by positivity
  field_simp [hden_ne]
  ring

private lemma gSol_radial : RadialSolution fPot gSol := by
  have hcont : ContDiff ℝ 2 gSol :=
    contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) (fun r => by positivity)
  have heven : Function.Even gSol := by
    intro r
    simp [gSol]
  have hpos : ∀ r, 0 < gSol r := fun r => by unfold gSol; positivity
  refine ⟨hcont, heven, hpos, ?_, ?_⟩
  · intro r hr
    rw [gSol_deriv_eq, (gSol_second_hasDerivAt r).deriv]
    dsimp [fPot, gSol]
    have hsq5 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
      rw [pow_succ, Real.sq_sqrt (by norm_num)]
    have hden_ne : 1 + r ^ 2 ≠ 0 := by positivity
    rw [div_pow, hsq5]
    field_simp [hr.ne', hden_ne]
    ring
  · rw [gSol_deriv_eq, (gSol_second_hasDerivAt 0).deriv]
    dsimp [fPot, gSol]
    have hsq5 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
      rw [pow_succ, Real.sq_sqrt (by norm_num)]
    rw [div_pow, hsq5]
    norm_num
    ring

private lemma not_affine_equiv :
    ¬ ∃ a b t : ℝ, ∀ r : ℝ, uSol r = a * gSol (b * r + t) := by
  rintro ⟨a, b, t, h⟩
  have hQ : ∀ r : ℝ, (1 + (b * r + t) ^ 2) ^ 2 - 5 * a ^ 2 * (1 + r ^ 2) = 0 := by
    intro r
    have hr := congrArg (fun x => x ^ 2) (h r)
    dsimp [uSol, gSol] at hr
    rw [inv_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)] at hr
    have h1 : 1 + r ^ 2 ≠ 0 := by positivity
    have h2 : (1 + (b * r + t) ^ 2) ^ 2 ≠ 0 := by positivity
    field_simp [h1, h2] at hr
    linarith
  have h4 :
      24 * b ^ 4 =
        ((1 + (b * 2 + t) ^ 2) ^ 2 - 5 * a ^ 2 * (1 + 2 ^ 2)) -
          4 * ((1 + (b * 1 + t) ^ 2) ^ 2 - 5 * a ^ 2 * (1 + 1 ^ 2)) +
          6 * ((1 + (b * 0 + t) ^ 2) ^ 2 - 5 * a ^ 2 * (1 + 0 ^ 2)) -
          4 * ((1 + (b * (-1) + t) ^ 2) ^ 2 - 5 * a ^ 2 * (1 + (-1) ^ 2)) +
          ((1 + (b * (-2) + t) ^ 2) ^ 2 - 5 * a ^ 2 * (1 + (-2) ^ 2)) := by
    ring
  rw [hQ 2, hQ 1, hQ 0, hQ (-1), hQ (-2)] at h4
  have hb0 : b = 0 := eq_zero_of_pow_eq_zero (by linarith : b ^ 4 = 0)
  have hq0 := hQ 0
  have hq1 := hQ 1
  rw [hb0] at hq0 hq1
  nlinarith

end OMA.P_mo_412745

theorem OMA.solution : type_of% @OMA.S_mo_412745.main :=
  ⟨OMA.P_mo_412745.fPot, OMA.P_mo_412745.uSol, OMA.P_mo_412745.gSol,
    OMA.P_mo_412745.fPot_contDiff, OMA.P_mo_412745.fPot_even,
    OMA.P_mo_412745.uSol_radial, OMA.P_mo_412745.gSol_radial,
    OMA.P_mo_412745.not_affine_equiv⟩
