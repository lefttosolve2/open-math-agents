import OMAStatements.S_mo_358431
import Mathlib

/-!
# Jacobian of the corrected Fenchel-Nielsen coordinate change

We prove `OMA.S_mo_358431.main` by evaluating `deriv` via the chain rule
(canceling the `ℓ`-derivative of `lengthArgument` and the derivative of
`twistScale` structurally before using `(b^2 - 1)(a^2 - 1 + k) = sinh(tau/2)^2 (sinh(ell/2)^2 + k)`).
-/

namespace OMA.P_mo_358431

open OMA.S_mo_358431

lemma arcosh_hasDerivAt {x : ℝ} (hx : 1 < x) :
    HasDerivAt Real.arcosh (1 / Real.sqrt (x ^ 2 - 1)) x := by
  have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
  have hx2_pos : 0 < x ^ 2 - 1 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (x ^ 2 - 1) := Real.sqrt_pos.mpr hx2_pos
  have hsum_ne : x + Real.sqrt (x ^ 2 - 1) ≠ 0 := by linarith
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const 1)
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 - 1))
      ((2 * x) / (2 * Real.sqrt (x ^ 2 - 1))) x :=
    hpow.sqrt hx2
  have hinside : HasDerivAt (fun t : ℝ => t + Real.sqrt (t ^ 2 - 1))
      (1 + (2 * x) / (2 * Real.sqrt (x ^ 2 - 1))) x :=
    (hasDerivAt_id x).add hsqrt
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t + Real.sqrt (t ^ 2 - 1)))
      ((1 + (2 * x) / (2 * Real.sqrt (x ^ 2 - 1))) / (x + Real.sqrt (x ^ 2 - 1))) x :=
    hinside.log hsum_ne
  have hderiv_eq :
      (1 + (2 * x) / (2 * Real.sqrt (x ^ 2 - 1))) / (x + Real.sqrt (x ^ 2 - 1)) =
        1 / Real.sqrt (x ^ 2 - 1) := by
    field_simp [hsq_pos.ne', hsum_ne]
    ring
  rw [hderiv_eq] at hlog
  change HasDerivAt (fun t => Real.arcosh t) (1 / Real.sqrt (x ^ 2 - 1)) x
  simpa only [Real.arcosh] using hlog

lemma main_proof (ell₀ ell tau : ℝ) (hell₀ : 0 < ell₀) (hell : 0 < ell) (htau : 0 < tau) :
    let k := (1 + Real.cosh (ell₀ / 2)) / 2
    deriv (fun x => newLength k x tau) ell * deriv (fun y => newTwist k ell y) tau -
      deriv (fun y => newLength k ell y) tau * deriv (fun x => newTwist k x tau) ell = 1 := by
  intro k
  set s : ℝ := Real.sinh (ell / 2)
  set c : ℝ := Real.cosh (ell / 2)
  set T : ℝ := Real.cosh (tau / 2)
  set U : ℝ := Real.sinh (tau / 2)
  have hs_pos : 0 < s := Real.sinh_pos_iff.mpr (by linarith)
  have hU_pos : 0 < U := Real.sinh_pos_iff.mpr (by linarith)
  have hc_pos : 0 < c := Real.cosh_pos (ell / 2)
  have hT_pos : 0 < T := Real.cosh_pos (tau / 2)
  have hcs : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (ell / 2)
  have hTU : T ^ 2 - U ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (tau / 2)
  have hT_gt : 1 < T := by nlinarith
  have hk_ge : 1 ≤ k := by
    dsimp only [k]
    have h1 : 1 ≤ Real.cosh (ell₀ / 2) := Real.one_le_cosh (ell₀ / 2)
    linarith
  have hk_pos : 0 < k := by linarith
  have hs2k_pos : 0 < s ^ 2 + k := by positivity
  set R : ℝ := Real.sqrt (s ^ 2 + k)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hs2k_pos
  have hR_sq : R ^ 2 = s ^ 2 + k := Real.sq_sqrt (le_of_lt hs2k_pos)
  have hs_lt_R : s < R := by nlinarith
  set a : ℝ := lengthArgument k ell tau
  have ha_eq : a = T * R / s := rfl
  have ha_gt : 1 < a := by
    rw [ha_eq, one_lt_div hs_pos]
    nlinarith
  have ha2_pos : 0 < a ^ 2 - 1 := by nlinarith
  have ha2k_pos : 0 < a ^ 2 - 1 + k := by linarith
  set b : ℝ := c * twistScale k a
  have hb_pos : 0 < b := by
    dsimp only [b, twistScale]
    positivity
  have hprod : (b ^ 2 - 1) * (a ^ 2 - 1 + k) = U ^ 2 * R ^ 2 := by
    have hb_sq : b ^ 2 = c ^ 2 * (a ^ 2 - 1) / (a ^ 2 - 1 + k) := by
      dsimp only [b, twistScale]
      rw [mul_div_assoc', div_pow, mul_pow, Real.sq_sqrt (le_of_lt ha2_pos),
        Real.sq_sqrt (le_of_lt ha2k_pos)]
    have hsa : s ^ 2 * (a ^ 2 - 1) = T ^ 2 * R ^ 2 - s ^ 2 := by
      rw [ha_eq, div_pow]
      field_simp [hs_pos.ne']
    rw [hb_sq]
    field_simp [ha2k_pos.ne']
    calc c ^ 2 * (a ^ 2 - 1) - (a ^ 2 - 1 + k)
        = (c ^ 2 - 1) * (a ^ 2 - 1) - k := by ring
      _ = s ^ 2 * (a ^ 2 - 1) - k := by rw [show c ^ 2 - 1 = s ^ 2 by linarith]
      _ = T ^ 2 * R ^ 2 - (s ^ 2 + k) := by rw [hsa]; ring
      _ = (T ^ 2 - 1) * R ^ 2 := by rw [← hR_sq]; ring
      _ = U ^ 2 * R ^ 2 := by rw [show T ^ 2 - 1 = U ^ 2 by linarith]
  have hb2_pos : 0 < b ^ 2 - 1 := by
    have hrhs : 0 < U ^ 2 * R ^ 2 := by positivity
    nlinarith
  have hb_gt : 1 < b := by nlinarith
  have hsqrt_prod : Real.sqrt (b ^ 2 - 1) * Real.sqrt (a ^ 2 - 1 + k) = U * R := by
    rw [← Real.sqrt_mul (le_of_lt hb2_pos), hprod, ← mul_pow,
      Real.sqrt_sq (mul_nonneg (le_of_lt hU_pos) (le_of_lt hR_pos))]
  have hd_ax : DifferentiableAt ℝ (fun x => lengthArgument k x tau) ell := by
    have hhalf : DifferentiableAt ℝ (fun x : ℝ => x / 2) ell :=
      (differentiableAt_id).div_const 2
    have hsinh : DifferentiableAt ℝ (fun x : ℝ => Real.sinh (x / 2)) ell :=
      Real.differentiableAt_sinh.comp ell hhalf
    have hrad : DifferentiableAt ℝ (fun x : ℝ => Real.sinh (x / 2) ^ 2 + k) ell :=
      (hsinh.pow 2).add_const k
    have hsqrt : DifferentiableAt ℝ (fun x : ℝ => Real.sqrt (Real.sinh (x / 2) ^ 2 + k)) ell :=
      hrad.sqrt hs2k_pos.ne'
    exact ((differentiableAt_const T).mul hsqrt).div hsinh hs_pos.ne'
  set a_ell : ℝ := deriv (fun x => lengthArgument k x tau) ell
  have h_ax : HasDerivAt (fun x => lengthArgument k x tau) a_ell ell := hd_ax.hasDerivAt
  have h_ay : HasDerivAt (fun y => lengthArgument k ell y) (U * (1 / 2) * (R / s)) tau := by
    have hcosh : HasDerivAt (fun y : ℝ => Real.cosh (y / 2)) (U * (1 / 2)) tau := by
      have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) tau := by
        simpa using (hasDerivAt_id tau).div_const 2
      exact (Real.hasDerivAt_cosh (tau / 2)).comp tau h1
    have hmul := hcosh.mul_const (R / s)
    have hfun : (fun y : ℝ => Real.cosh (y / 2) * (R / s)) =
        (fun y => lengthArgument k ell y) := by
      ext y
      simp [lengthArgument, R, s, mul_div_assoc]
    rw [hfun] at hmul
    exact hmul
  set a_tau : ℝ := U * (1 / 2) * (R / s)
  have hd_g : DifferentiableAt ℝ (twistScale k) a := by
    have hnum : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (t ^ 2 - 1)) a :=
      ((differentiableAt_id.pow 2).sub_const 1).sqrt ha2_pos.ne'
    have hden : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (t ^ 2 - 1 + k)) a :=
      (((differentiableAt_id.pow 2).sub_const 1).add_const k).sqrt ha2k_pos.ne'
    exact hnum.div hden (Real.sqrt_pos.mpr ha2k_pos).ne'
  set g' : ℝ := deriv (twistScale k) a
  have h_g : HasDerivAt (twistScale k) g' a := hd_g.hasDerivAt
  have h_cosh : HasDerivAt (fun x : ℝ => Real.cosh (x / 2)) (s * (1 / 2)) ell := by
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) ell := by
      simpa using (hasDerivAt_id ell).div_const 2
    exact (Real.hasDerivAt_cosh (ell / 2)).comp ell h1
  have h_Lx : HasDerivAt (fun x => newLength k x tau)
      (2 * (1 / Real.sqrt (a ^ 2 - 1) * a_ell)) ell := by
    have h := ((arcosh_hasDerivAt ha_gt).comp ell h_ax).const_mul 2
    simpa only [Function.comp_def, newLength] using h
  have h_Ly : HasDerivAt (fun y => newLength k ell y)
      (2 * (1 / Real.sqrt (a ^ 2 - 1) * a_tau)) tau := by
    have h := ((arcosh_hasDerivAt ha_gt).comp tau h_ay).const_mul 2
    simpa only [Function.comp_def, newLength] using h
  have h_bx : HasDerivAt (fun x => Real.cosh (x / 2) * twistScale k (lengthArgument k x tau))
      (s * (1 / 2) * twistScale k a + c * (g' * a_ell)) ell := by
    change HasDerivAt ((fun x => Real.cosh (x / 2)) * (twistScale k ∘ fun x => lengthArgument k x tau))
      (s * (1 / 2) * twistScale k (lengthArgument k ell tau) + Real.cosh (ell / 2) * (g' * a_ell)) ell
    exact h_cosh.mul (h_g.comp ell h_ax)
  have h_by : HasDerivAt (fun y => Real.cosh (ell / 2) * twistScale k (lengthArgument k ell y))
      (c * (g' * a_tau)) tau := by
    have hg := h_g.comp tau h_ay
    simpa only [Function.comp_def] using hg.const_mul c
  have h_Tx : HasDerivAt (fun x => newTwist k x tau)
      ((-2) * (1 / Real.sqrt (b ^ 2 - 1) * (s * (1 / 2) * twistScale k a + c * (g' * a_ell)))) ell := by
    have h := ((arcosh_hasDerivAt hb_gt).comp ell h_bx).const_mul (-2)
    simpa only [Function.comp_def, newTwist] using h
  have h_Ty : HasDerivAt (fun y => newTwist k ell y)
      ((-2) * (1 / Real.sqrt (b ^ 2 - 1) * (c * (g' * a_tau)))) tau := by
    have h := ((arcosh_hasDerivAt hb_gt).comp tau h_by).const_mul (-2)
    simpa only [Function.comp_def, newTwist] using h
  rw [h_Lx.deriv, h_Ty.deriv, h_Ly.deriv, h_Tx.deriv]
  have hsq_a2 : Real.sqrt (a ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr ha2_pos).ne'
  have hsq_b2 : Real.sqrt (b ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hb2_pos).ne'
  have hsq_a2k : Real.sqrt (a ^ 2 - 1 + k) ≠ 0 := (Real.sqrt_pos.mpr ha2k_pos).ne'
  have hts : twistScale k a = Real.sqrt (a ^ 2 - 1) / Real.sqrt (a ^ 2 - 1 + k) := rfl
  calc 2 * (1 / Real.sqrt (a ^ 2 - 1) * a_ell) * ((-2) * (1 / Real.sqrt (b ^ 2 - 1) * (c * (g' * a_tau)))) -
        2 * (1 / Real.sqrt (a ^ 2 - 1) * a_tau) *
          ((-2) * (1 / Real.sqrt (b ^ 2 - 1) * (s * (1 / 2) * twistScale k a + c * (g' * a_ell))))
      = 4 * a_tau * (s * (1 / 2)) * twistScale k a /
          (Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1)) := by
        field_simp [hsq_a2, hsq_b2]
        ring
    _ = 4 * (U * (1 / 2) * (R / s)) * (s * (1 / 2)) *
          (Real.sqrt (a ^ 2 - 1) / Real.sqrt (a ^ 2 - 1 + k)) /
          (Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1)) := by
        rw [hts]
    _ = (U * R) / (Real.sqrt (b ^ 2 - 1) * Real.sqrt (a ^ 2 - 1 + k)) := by
        field_simp [hs_pos.ne', hsq_a2, hsq_b2, hsq_a2k]
        ring
    _ = (U * R) / (U * R) := by rw [hsqrt_prod]
    _ = 1 := div_self (mul_ne_zero hU_pos.ne' hR_pos.ne')

end OMA.P_mo_358431

theorem OMA.solution : type_of% @OMA.S_mo_358431.main :=
  OMA.P_mo_358431.main_proof
