import OMAStatements.S_mo_432601
import Mathlib

/-!
Take `f x = ‖x‖ ^ (2 k + 2)` and `g = -f`. Both are smooth, `f` has a strict minimum and `g` a
strict maximum at the origin, and `f x - g x = (2 ‖x‖ ^ (k + 2)) * ‖x‖ ^ k`, where the first factor
tends to `0` at the origin.
-/

theorem OMA.solution : type_of% @OMA.S_mo_432601.main := by
  intro n k
  refine ⟨fun x => (‖x‖ ^ 2) ^ (k + 1), fun x => -(‖x‖ ^ 2) ^ (k + 1),
    (contDiff_norm_sq ℝ).pow (k + 1), ((contDiff_norm_sq ℝ).pow (k + 1)).neg, ?_, ?_, ?_⟩
  · have hc : Continuous fun x : EuclideanSpace ℝ (Fin n) => 2 * ‖x‖ ^ (k + 2) := by fun_prop
    have h1 : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin n) => 2 * ‖x‖ ^ (k + 2))
        (nhds 0) (nhds 0) := by
      have h0 := hc.tendsto 0
      rwa [norm_zero, zero_pow (by omega : k + 2 ≠ 0), mul_zero] at h0
    have h2 : Asymptotics.IsLittleO (nhds 0)
        (fun x : EuclideanSpace ℝ (Fin n) => 2 * ‖x‖ ^ (k + 2)) (fun _ => (1 : ℝ)) :=
      (Asymptotics.isLittleO_one_iff ℝ).mpr h1
    have h3 := h2.mul_isBigO
      (Asymptotics.isBigO_refl (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ k) (nhds 0))
    refine h3.congr (fun x => ?_) (fun x => ?_)
    · show 2 * ‖x‖ ^ (k + 2) * ‖x‖ ^ k = (‖x‖ ^ 2) ^ (k + 1) - -(‖x‖ ^ 2) ^ (k + 1)
      ring
    · show 1 * ‖x‖ ^ k = ‖x‖ ^ k
      rw [one_mul]
  · intro x hx
    show (‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ (k + 1) < (‖x‖ ^ 2) ^ (k + 1)
    rw [norm_zero, zero_pow two_ne_zero, zero_pow (by omega : k + 1 ≠ 0)]
    exact pow_pos (pow_pos (norm_pos_iff.mpr hx) 2) (k + 1)
  · intro x hx
    show -(‖x‖ ^ 2) ^ (k + 1) < -(‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ (k + 1)
    rw [norm_zero, zero_pow two_ne_zero, zero_pow (by omega : k + 1 ≠ 0), neg_zero, neg_lt_zero]
    exact pow_pos (pow_pos (norm_pos_iff.mpr hx) 2) (k + 1)
