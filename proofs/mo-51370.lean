import OMAStatements.S_mo_51370
import Mathlib

/-!
# mo-51370: a C1 piecewise-quadratic smoothing of hinge loss

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/51370 (the Huber-type quadratic window is the
construction from the answers there).

Proof. Let `h t = (max t 0)^2`, which is C1 with derivative `2 * max t 0`. Take
`f x = (h (1 - x + ρ) - h (1 - x - ρ)) / (4 ρ)`. For `1 - x ≥ ρ` this is
`((1-x+ρ)^2 - (1-x-ρ)^2) / (4ρ) = 1 - x`, for `|1 - x| < ρ` it is `(1-x+ρ)^2 / (4ρ)`,
and for `1 - x ≤ -ρ` it is `0`.
-/

namespace OMA.P51370

/-- The squared positive part. -/
noncomputable def h (t : ℝ) : ℝ := (max t 0) ^ 2

theorem h_of_nonpos {t : ℝ} (ht : t ≤ 0) : h t = 0 := by
  simp [h, max_eq_right ht]

theorem h_of_nonneg {t : ℝ} (ht : 0 ≤ t) : h t = t ^ 2 := by
  simp [h, max_eq_left ht]

theorem hasDerivAt_h (t : ℝ) : HasDerivAt h (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [max_eq_right ht.le, mul_zero]
    have he : h =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with y hy
      exact h_of_nonpos (le_of_lt hy)
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he
  · subst ht
    rw [max_self, mul_zero]
    have h1 : HasDerivWithinAt h 0 (Set.Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr ?_ ?_
      · intro y hy
        exact h_of_nonpos hy
      · exact h_of_nonpos le_rfl
    have h2 : HasDerivWithinAt h 0 (Set.Ici 0) 0 := by
      have h3 : HasDerivWithinAt (fun y : ℝ => y ^ 2) 0 (Set.Ici 0) 0 := by
        have := (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt (s := Set.Ici 0)
        simpa using this
      refine h3.congr ?_ ?_
      · intro y hy
        exact h_of_nonneg hy
      · exact h_of_nonneg le_rfl
    have h4 := h1.union h2
    rw [Set.Iic_union_Ici] at h4
    exact hasDerivWithinAt_univ.mp h4
  · rw [max_eq_left ht.le]
    have he : h =ᶠ[nhds t] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact h_of_nonneg (le_of_lt hy)
    have h3 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact h3.congr_of_eventuallyEq he

theorem contDiff_h : ContDiff ℝ 1 h := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_h t).differentiableAt, ?_⟩
  have : deriv h = fun t => 2 * max t 0 := funext fun t => (hasDerivAt_h t).deriv
  rw [this]
  fun_prop

end OMA.P51370

open OMA.P51370 in
theorem OMA.solution : type_of% @OMA.S_mo_51370.main := by
  intro ρ hρ
  refine ⟨fun x => (h (1 - x + ρ) - h (1 - x - ρ)) / (4 * ρ), ?_, ?_, ?_⟩
  · have a : ContDiff ℝ 1 fun x : ℝ => h (1 - x + ρ) :=
      contDiff_h.comp (by fun_prop)
    have b : ContDiff ℝ 1 fun x : ℝ => h (1 - x - ρ) :=
      contDiff_h.comp (by fun_prop)
    exact (a.sub b).div_const _
  · intro x hx
    show (h (1 - x + ρ) - h (1 - x - ρ)) / (4 * ρ) = max 0 (1 - x)
    rcases le_abs.mp hx with hx | hx
    · have e1 : h (1 - x + ρ) = 0 := h_of_nonpos (by linarith)
      have e2 : h (1 - x - ρ) = 0 := h_of_nonpos (by linarith)
      have e3 : max 0 (1 - x) = 0 := max_eq_left (by linarith)
      rw [e1, e2, e3]
      simp
    · have e1 : h (1 - x + ρ) = (1 - x + ρ) ^ 2 := h_of_nonneg (by linarith)
      have e2 : h (1 - x - ρ) = (1 - x - ρ) ^ 2 := h_of_nonneg (by linarith)
      have e3 : max 0 (1 - x) = 1 - x := max_eq_right (by linarith)
      rw [e1, e2, e3]
      field_simp
      ring
  · intro x hx
    show (h (1 - x + ρ) - h (1 - x - ρ)) / (4 * ρ) = (1 - x + ρ) ^ 2 / (4 * ρ)
    rw [abs_lt] at hx
    have e1 : h (1 - x + ρ) = (1 - x + ρ) ^ 2 := h_of_nonneg (by linarith)
    have e2 : h (1 - x - ρ) = 0 := h_of_nonpos (by linarith)
    rw [e1, e2]
    simp
