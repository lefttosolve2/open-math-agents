import OMAStatements.S_mo_288391
import Mathlib

namespace OMA.MO288391

open OMA.S_mo_288391

lemma diff_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (deriv f) := by
  have h := (contDiff_succ_iff_deriv (n := 1) (f := f)).1 (by rw [one_add_one_eq_two]; exact hf)
  exact h.2.2.differentiable one_ne_zero

end OMA.MO288391

theorem OMA.solution : type_of% @OMA.S_mo_288391.main := by
  intro V x z hV hVpos hx hz hunit hray1 hray2 s n
  have hxd : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hzd : Differentiable ℝ z := hz.differentiable (by norm_num)
  have hx'd : Differentiable ℝ (deriv x) := OMA.MO288391.diff_deriv hx
  have hz'd : Differentiable ℝ (deriv z) := OMA.MO288391.diff_deriv hz
  have hVd : Differentiable ℝ V := hV.differentiable one_ne_zero
  set a := deriv x s with ha
  set b := deriv z s with hb
  set a2 := deriv (deriv x) s with ha2
  set b2 := deriv (deriv z) s with hb2
  set p : ℝ × ℝ := (x s, z s) with hp
  set w := V p with hw
  set D := fderiv ℝ V p with hD
  set Vx := D (1, 0) with hVx
  set Vz := D (0, 1) with hVz
  have hwpos : 0 < w := hVpos p
  have hwne : w ≠ 0 := hwpos.ne'
  have hDlin : ∀ u v : ℝ, D (u, v) = u * Vx + v * Vz := by
    intro u v
    have : ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hcurve : HasDerivAt (fun t => (x t, z t)) (a, b) s :=
    (hxd s).hasDerivAt.prodMk (hzd s).hasDerivAt
  have hVcurve : HasDerivAt (fun t => V (x t, z t)) (a * Vx + b * Vz) s := by
    have := (hVd p).hasFDerivAt.comp_hasDerivAt s hcurve
    rw [← hDlin]
    exact this
  have hinvV : HasDerivAt (fun t => (V (x t, z t))⁻¹) (-(a * Vx + b * Vz) / w ^ 2) s :=
    hVcurve.inv hwne
  have hfinv : HasFDerivAt (fun q => (V q)⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(w ^ 2)⁻¹)).comp D) p :=
    (hasFDerivAt_inv hwne).comp p (hVd p).hasFDerivAt
  have hR : ∀ u v : ℝ, fderiv ℝ (fun q => (V q)⁻¹) p (u, v) = (u * Vx + v * Vz) * -(w ^ 2)⁻¹ := by
    intro u v
    rw [hfinv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, hDlin]
    simp
  have e1 : w * a2 = (a * Vx + b * Vz) * a - Vx := by
    have h := hray1 s
    have hm : HasDerivAt (fun t => (V (x t, z t))⁻¹ * deriv x t)
        (-(a * Vx + b * Vz) / w ^ 2 * deriv x s + (V (x s, z s))⁻¹ * deriv (deriv x) s) s :=
      hinvV.mul (hx'd s).hasDerivAt
    rw [hm.deriv, ← hp, hR] at h
    rw [← ha2, ← ha, ← hw] at h
    have h' := congrArg (fun y => w ^ 2 * y) h
    have l : w ^ 2 * (-(a * Vx + b * Vz) / w ^ 2 * a + w⁻¹ * a2)
        = -(a * Vx + b * Vz) * a + w * a2 := by
      field_simp
    have r : w ^ 2 * ((1 * Vx + 0 * Vz) * -(w ^ 2)⁻¹) = -Vx := by
      field_simp; ring
    linarith
  have e2 : w * b2 = (a * Vx + b * Vz) * b - Vz := by
    have h := hray2 s
    have hm : HasDerivAt (fun t => (V (x t, z t))⁻¹ * deriv z t)
        (-(a * Vx + b * Vz) / w ^ 2 * deriv z s + (V (x s, z s))⁻¹ * deriv (deriv z) s) s :=
      hinvV.mul (hz'd s).hasDerivAt
    rw [hm.deriv, ← hp, hR] at h
    rw [← hb2, ← hb, ← hw] at h
    have h' := congrArg (fun y => w ^ 2 * y) h
    have l : w ^ 2 * (-(a * Vx + b * Vz) / w ^ 2 * b + w⁻¹ * b2)
        = -(a * Vx + b * Vz) * b + w * b2 := by
      field_simp
    have r : w ^ 2 * ((0 * Vx + 1 * Vz) * -(w ^ 2)⁻¹) = -Vz := by
      field_simp; ring
    linarith
  have hFxt : deriv (fun t => OMA.S_mo_288391.Fx x z t n) s = a - n * b2 := by
    have : HasDerivAt (fun t => x t - n * deriv z t) (a - n * b2) s :=
      (hxd s).hasDerivAt.sub ((hz'd s).hasDerivAt.const_mul n)
    exact this.deriv
  have hFzt : deriv (fun t => OMA.S_mo_288391.Fz x z t n) s = b + n * a2 := by
    have : HasDerivAt (fun t => z t + n * deriv x t) (b + n * a2) s :=
      (hzd s).hasDerivAt.add ((hx'd s).hasDerivAt.const_mul n)
    exact this.deriv
  have hcx : HasDerivAt (fun m => OMA.S_mo_288391.Fx x z s m) (-b) n := by
    have : HasDerivAt (fun m : ℝ => x s - m * b) (0 - 1 * b) n :=
      (hasDerivAt_const n (x s)).sub ((hasDerivAt_id n).mul_const b)
    rw [zero_sub, one_mul] at this
    exact this
  have hcz : HasDerivAt (fun m => OMA.S_mo_288391.Fz x z s m) a n := by
    have : HasDerivAt (fun m : ℝ => z s + m * a) (0 + 1 * a) n :=
      (hasDerivAt_const n (z s)).add ((hasDerivAt_id n).mul_const a)
    rw [zero_add, one_mul] at this
    exact this
  have hFxm : deriv (fun m => OMA.S_mo_288391.Fx x z s m) n = -b := hcx.deriv
  have hFzm : deriv (fun m => OMA.S_mo_288391.Fz x z s m) n = a := hcz.deriv
  have hvn : deriv (fun m => V (OMA.S_mo_288391.Fx x z s m, OMA.S_mo_288391.Fz x z s m)) 0 = -b * Vx + a * Vz := by
    have hc : HasDerivAt (fun m => (OMA.S_mo_288391.Fx x z s m, OMA.S_mo_288391.Fz x z s m)) (-b, a) 0 := by
      have h1 : HasDerivAt (fun m : ℝ => x s - m * b) (0 - 1 * b) 0 :=
        (hasDerivAt_const 0 (x s)).sub ((hasDerivAt_id 0).mul_const b)
      have h2 : HasDerivAt (fun m : ℝ => z s + m * a) (0 + 1 * a) 0 :=
        (hasDerivAt_const 0 (z s)).add ((hasDerivAt_id 0).mul_const a)
      simp only [zero_sub, one_mul, zero_add] at h1 h2
      exact h1.prodMk h2
    have hc0 : (OMA.S_mo_288391.Fx x z s 0, OMA.S_mo_288391.Fz x z s 0) = p := by simp [OMA.S_mo_288391.Fx, OMA.S_mo_288391.Fz, hp]
    have hVp : HasFDerivAt V D (OMA.S_mo_288391.Fx x z s 0, OMA.S_mo_288391.Fz x z s 0) := by
      rw [hc0]; exact (hVd p).hasFDerivAt
    have hd : HasDerivAt (fun m => V (OMA.S_mo_288391.Fx x z s m, OMA.S_mo_288391.Fz x z s m))
        (D (-b, a)) 0 := hVp.comp_hasDerivAt (0 : ℝ) hc
    rw [hd.deriv, hDlin]
  have hu : a ^ 2 + b ^ 2 = 1 := hunit s
  dsimp only
  rw [hFxt, hFzt, hFxm, hFzm, hvn]
  refine ⟨?_, ?_, ?_⟩
  · have key : w ^ 2 * ((a - n * b2) ^ 2 + (b + n * a2) ^ 2)
        = w ^ 2 * (1 + n / w * (-b * Vx + a * Vz)) ^ 2 := by
      have l : w ^ 2 * ((a - n * b2) ^ 2 + (b + n * a2) ^ 2)
          = (w * a - n * (w * b2)) ^ 2 + (w * b + n * (w * a2)) ^ 2 := by ring
      have r0 : w * (1 + n / w * (-b * Vx + a * Vz)) = w + n * (-b * Vx + a * Vz) := by
        field_simp
      have r : w ^ 2 * (1 + n / w * (-b * Vx + a * Vz)) ^ 2
          = (w + n * (-b * Vx + a * Vz)) ^ 2 := by
        rw [← r0]; ring
      rw [l, r, e1, e2]
      linear_combination (w ^ 2 + n ^ 2 * ((a * Vx + b * Vz) ^ 2 - Vx ^ 2 - Vz ^ 2)) * hu
    exact mul_left_cancel₀ (pow_ne_zero 2 hwne) key
  · have : w * ((a - n * b2) * -b + (b + n * a2) * a) = 0 := by
      linear_combination (n * a) * e1 + (n * b) * e2 + (n * (a * Vx + b * Vz)) * hu
    exact (mul_eq_zero.1 this).resolve_left hwne
  · linear_combination hu
