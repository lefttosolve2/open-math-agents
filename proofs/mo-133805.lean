import OMAStatements.S_mo_133805
namespace OMA.X_mo_133805
open OMA.S_mo_133805
open scoped ContDiff

lemma G020 (b : F) (r : ℝ) : G b 0 2 0 r = fun _ => 0 := by
  funext z; simp [G, C]

lemma G121 (b : F) (r : ℝ) : G b 1 2 1 r = fun _ => 0 := by
  funext z; simp [G, C]

lemma scal_eq (b : F) (r z : ℝ) (hr : r ≠ 0) :
    scal b r z = -(r^2/2) * (deriv (fun t => b t z) r)^2 := by
  simp [scal, K, Fin.sum_univ_three, E, G, C]
  rw [G020, G121]
  simp only [deriv_const]
  field_simp
  ring

/-- The profile function. -/
noncomputable def φ (s : ℝ) : ℝ := expNegInvGlue (1 - s)

lemma φ_contDiff : ContDiff ℝ ∞ φ :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

lemma φ_zero {s : ℝ} (h : 1 ≤ s) : φ s = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

lemma hasDerivAt_glue {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * (x^2)⁻¹) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (x^2)⁻¹) x := by
    have := ((hasDerivAt_inv hx.ne').neg).exp
    simpa using this
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [expNegInvGlue, not_le.mpr hy]

lemma deriv_b {r z : ℝ} (hr : 0 < r) (h : r^2 + z^2 < 1) :
    deriv (fun t => φ (t^2 + z^2)) r ≠ 0 := by
  have hx : 0 < 1 - (r^2 + z^2) := by linarith
  have h1 := hasDerivAt_glue hx
  have h2 : HasDerivAt (fun t : ℝ => 1 - (t^2 + z^2)) (-(2 * r)) r := by
    have := (((hasDerivAt_id r).pow 2).add_const (z^2)).const_sub 1
    simpa using this
  have h3 := h1.comp r h2
  have h4 : deriv (fun t => φ (t^2 + z^2)) r = _ := h3.deriv
  rw [h4]
  have : 0 < Real.exp (-(1 - (r ^ 2 + z ^ 2))⁻¹) * ((1 - (r ^ 2 + z ^ 2)) ^ 2)⁻¹ := by positivity
  have h5 : -(2 * r) ≠ 0 := by linarith
  exact mul_ne_zero this.ne' h5

end OMA.X_mo_133805

open OMA.S_mo_133805 OMA.X_mo_133805 in
theorem OMA.solution : type_of% @OMA.S_mo_133805.main := by
  refine ⟨fun p => φ ((p 0)^2 + (p 1)^2 + (p 2)^2), fun r z => φ (r^2 + z^2), ?_, ?_, ?_, ?_, ?_⟩
  · apply φ_contDiff.comp
    fun_prop
  · intro p v hv
    by_contra hneg
    rw [not_lt] at hneg
    simp only [twist] at hneg
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0 - p 1 * φ ((p 0)^2 + (p 1)^2 + (p 2)^2) * v 2), sq_nonneg (v 1 + p 0 * φ ((p 0)^2 + (p 1)^2 + (p 2)^2) * v 2), sq_nonneg (v 2)]
    rw [h2] at hneg
    simp only [mul_zero, sub_zero, add_zero] at hneg
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    apply hv
    funext i
    fin_cases i <;> simp [h0, h1, h2]
  · intro p
    simp only
    rw [Real.sq_sqrt (by positivity)]
  · intro r z hr h
    rw [scal_eq _ _ _ hr.ne']
    have := deriv_b hr h
    have h2 : 0 < (deriv (fun t => φ (t^2 + z^2)) r)^2 := by positivity
    have h3 : 0 < r^2/2 := by positivity
    nlinarith
  · rintro p (h | h) v
    · simp [twist, φ_zero h]
    · have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      simp [twist, h0, h1]
