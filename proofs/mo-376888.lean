import OMAStatements.S_mo_376888

open MeasureTheory OMA.S_mo_376888

theorem OMA.solution : type_of% @OMA.S_mo_376888.main := by
  let p (x : ℝ) := x / (1+x^2)
  have hpos (x : ℝ) : 0 < 1+x^2 := by positivity
  have hder (x : ℝ) : HasDerivAt p ((1-x^2)/(1+x^2)^2) x := by
    have ht : HasDerivAt (fun x : ℝ => 1+x^2) (2*x) x := by
      simpa using (((hasDerivAt_id x).fun_pow 2).const_add 1)
    convert (hasDerivAt_id x).div ht (hpos x).ne' using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have hLip : LipschitzWith 1 p := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hder x).differentiableAt)
    intro x
    change ‖deriv p x‖ ≤ 1
    rw [(hder x).deriv, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hpos x) 2)]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x^2), sq_nonneg x]
  have hz : p ⁻¹' ({0} : Set ℝ) = {0} := by
    ext x
    simp [p, (hpos x).ne']
  refine ⟨p,⟨1,hLip⟩,?_,by rw [hz]; exact isCompact_singleton,1/4,by norm_num,?_⟩
  · filter_upwards [volume.ae_ne (1 : ℝ), volume.ae_ne (-1 : ℝ)] with x hx hy
    rw [(hder x).deriv]
    refine abs_pos.mpr (div_ne_zero ?_ (pow_ne_zero _ (hpos x).ne'))
    intro hh
    have hf : (x-1)*(x+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hf with h | h
    · exact hx (by linarith)
    · exact hy (by linarith)
  · rintro ⟨f,g,_,hg,_,_,_,hgf⟩
    let a := 2 - Real.sqrt 3
    let b := 2 + Real.sqrt 3
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have ha : a ∈ p ⁻¹' ({1/4} : Set ℝ) := by
      change p a = 1/4
      unfold p a
      field_simp
      nlinarith
    have hb : b ∈ p ⁻¹' ({1/4} : Set ℝ) := by
      change p b = 1/4
      unfold p b
      field_simp
      nlinarith
    have hga := hg ha
    have hgb := hg hb
    rw [hz] at hga hgb
    have he : g a = g b := hga.trans hgb.symm
    have hab : a = b := (hgf ha).symm.trans ((congrArg f he).trans (hgf hb))
    have hsp : 0 < Real.sqrt 3 := by positivity
    dsimp [a,b] at hab
    linarith
