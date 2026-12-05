import OMAStatements.S_mo_412745
import Mathlib

theorem OMA412745_d1 (r : ℝ) : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
  have h := ((hasDerivAt_id' r).fun_pow 2).const_add 1
  refine h.congr_deriv ?_
  norm_num

theorem OMA412745_U1 (c r : ℝ) :
    HasDerivAt (fun r : ℝ => c / (1 + r ^ 2)) (-(2 * c * r) / (1 + r ^ 2) ^ 2) r := by
  have h := (hasDerivAt_const r c).fun_div (OMA412745_d1 r) (by positivity)
  refine h.congr_deriv ?_
  ring

theorem OMA412745_U2 (c r : ℝ) :
    HasDerivAt (fun r : ℝ => -(2 * c * r) / (1 + r ^ 2) ^ 2)
      (c * (6 * r ^ 2 - 2) / (1 + r ^ 2) ^ 3) r := by
  have hn : HasDerivAt (fun r : ℝ => -(2 * c * r)) (-(2 * c * 1)) r :=
    ((hasDerivAt_id' r).const_mul (2 * c)).neg
  have hd := (OMA412745_d1 r).fun_pow 2
  have h := hn.fun_div hd (by positivity)
  refine h.congr_deriv ?_
  have h0 : (1 + r ^ 2) ≠ 0 := by positivity
  field_simp
  ring

theorem OMA412745_S (r : ℝ) :
    HasDerivAt (fun r : ℝ => √(1 + r ^ 2)) (r / √(1 + r ^ 2)) r := by
  have h := (OMA412745_d1 r).sqrt (by positivity)
  refine h.congr_deriv ?_
  ring

theorem OMA412745_G1 (r : ℝ) :
    HasDerivAt (fun r : ℝ => 1 / √(1 + r ^ 2)) (-r / √(1 + r ^ 2) ^ 3) r := by
  have h := (hasDerivAt_const r (1 : ℝ)).fun_div (OMA412745_S r) (by positivity)
  refine h.congr_deriv ?_
  have h0 : √(1 + r ^ 2) ≠ 0 := by positivity
  field_simp
  ring

theorem OMA412745_G2 (r : ℝ) :
    HasDerivAt (fun r : ℝ => -r / √(1 + r ^ 2) ^ 3)
      ((2 * √(1 + r ^ 2) ^ 2 - 3) / √(1 + r ^ 2) ^ 5) r := by
  have hn : HasDerivAt (fun r : ℝ => -r) (-1) r := (hasDerivAt_id' r).neg
  have hd := (OMA412745_S r).fun_pow 3
  have h := hn.fun_div hd (by positivity)
  refine h.congr_deriv ?_
  have hs : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have h0 : 0 < √(1 + r ^ 2) := by positivity
  generalize √(1 + r ^ 2) = s at hs h0 ⊢
  have h1 : s ≠ 0 := h0.ne'
  field_simp
  ring_nf
  linear_combination (-3 * s ^ 2) * hs

theorem OMA.solution : type_of% @OMA.S_mo_412745.main := by
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = 5 :=
    ⟨√5, by positivity, Real.sq_sqrt (by norm_num)⟩
  have hdU : deriv (fun r : ℝ => c / (1 + r ^ 2)) = fun r => -(2 * c * r) / (1 + r ^ 2) ^ 2 :=
    funext (fun r => (OMA412745_U1 c r).deriv)
  have hdG : deriv (fun r : ℝ => 1 / √(1 + r ^ 2)) = fun r => -r / √(1 + r ^ 2) ^ 3 :=
    funext (fun r => (OMA412745_G1 r).deriv)
  refine ⟨fun r => -3 / (1 + r ^ 2) ^ 2, fun r => c / (1 + r ^ 2), fun r => 1 / √(1 + r ^ 2),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.div (by fun_prop) (fun r => by positivity)
  · intro r
    simp
  · refine ⟨contDiff_const.div (by fun_prop) (fun r => by positivity), fun r => by simp,
      fun r => by positivity, ?_, ?_⟩
    · intro r hr
      rw [hdU, (OMA412745_U2 c r).deriv]
      have h0 : (1 + r ^ 2) ≠ 0 := by positivity
      have hr0 : r ≠ 0 := hr.ne'
      field_simp
      ring_nf
      linarith
    · rw [hdU, (OMA412745_U2 c 0).deriv]
      linear_combination (-c) * hc
  · refine ⟨contDiff_const.div ((show ContDiff ℝ 2 (fun r : ℝ => 1 + r ^ 2) by fun_prop).sqrt
        (fun r => by positivity)) (fun r => by positivity), fun r => by simp,
      fun r => by positivity, ?_, ?_⟩
    · intro r hr
      rw [hdG, (OMA412745_G2 r).deriv]
      have hs : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
      have h0 : 0 < √(1 + r ^ 2) := by positivity
      beta_reduce
      generalize √(1 + r ^ 2) = s at hs h0 ⊢
      rw [← hs]
      have h1 : s ≠ 0 := h0.ne'
      have hr0 : r ≠ 0 := hr.ne'
      field_simp
      ring
    · rw [hdG, (OMA412745_G2 0).deriv]
      norm_num
  · rintro ⟨a, b, t, hab⟩
    have key : ∀ r : ℝ, 5 * (1 + (b * r + t) ^ 2) = a ^ 2 * (1 + r ^ 2) ^ 2 := by
      intro r
      have h := hab r
      have hs : √(1 + (b * r + t) ^ 2) ^ 2 = 1 + (b * r + t) ^ 2 := Real.sq_sqrt (by positivity)
      have h0 : 0 < √(1 + (b * r + t) ^ 2) := by positivity
      beta_reduce at h
      generalize √(1 + (b * r + t) ^ 2) = s at hs h0 h
      have h1 : s ≠ 0 := h0.ne'
      have h2 : c * s = a * (1 + r ^ 2) := by
        field_simp at h
        linarith
      calc 5 * (1 + (b * r + t) ^ 2) = (c * s) ^ 2 := by rw [mul_pow, hc, hs]
        _ = a ^ 2 * (1 + r ^ 2) ^ 2 := by rw [h2]; ring
    have e0 := key 0
    have e1 := key 1
    have e2 := key (-1)
    have e3 := key 2
    have e4 := key (-2)
    have ha2 : a ^ 2 = 0 := by
      linear_combination (-1 / 24) * (e4 - 4 * e2 + 6 * e0 - 4 * e1 + e3)
    have ha : a = 0 := by simpa using ha2
    have h := hab 0
    rw [ha] at h
    simp at h
    exact hc0.ne' h
