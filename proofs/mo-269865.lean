import OMAStatements.S_mo_269865

namespace OMA.S_mo_269865
open MeasureTheory Matrix
open scoped Matrix

noncomputable def rot (t : ℝ) : G :=
  ⟨!![Real.cos (2*t), Real.sin (2*t); -Real.sin (2*t), Real.cos (2*t)], by
    rw [Matrix.det_fin_two_of]
    nlinarith [Real.sin_sq_add_cos_sq (2*t)]⟩

lemma rot_add (s t : ℝ) : rot (s+t) = rot s * rot t := by
  apply Subtype.ext
  change (rot (s+t)).val = (rot s).val * (rot t).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, show 2*(s+t) = 2*s+2*t by ring,
      Real.sin_add, Real.cos_add] <;> ring

lemma rot_zero : rot 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

lemma rot_pi : rot Real.pi = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

lemma rot_deriv (i j : Fin 2) :
    HasDerivAt (fun t => (rot t).val i j) (!![(0:ℝ),2;-2,0] i j) 0 := by
  have h (x : ℝ) : HasDerivAt (fun t : ℝ => 2*t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  fin_cases i <;> fin_cases j
  · simpa [rot] using (h 0).cos
  · simpa [rot] using (h 0).sin
  · simpa [rot] using (h 0).sin.fun_neg
  · simpa [rot] using (h 0).cos

lemma gaussian_deriv (x : ℝ) :
    HasDerivAt (wave 1) (-(x : ℂ) * wave 1 x) x := by
  have h : HasDerivAt (fun x : ℝ => -(x^2)/2) (-x) x := by
    convert (((hasDerivAt_id x).pow 2).fun_neg.div_const 2) using 1 <;>
      first | rfl | (simp [id]; ring)
  have hw : wave 1 = (fun y : ℝ => (Real.exp (-(y^2)/2) : ℂ)) := by
    funext y
    simp [wave]
  rw [hw]
  simpa [mul_comm] using h.exp.ofReal_comp

lemma gaussian_deriv2 (x : ℝ) :
    deriv (deriv (wave 1)) x = ((x : ℂ)^2 - 1) * wave 1 x := by
  have h : deriv (wave 1) = fun y : ℝ => -(y : ℂ) * wave 1 y :=
    funext fun y => (gaussian_deriv y).deriv
  rw [h]
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  rw [(hd.fun_neg.fun_mul (gaussian_deriv x)).deriv]
  ring

lemma gaussian_generator (x : ℝ) :
    generator 0 2 (-2) (wave 1) x = Complex.I * wave 1 x := by
  rw [generator, gaussian_deriv2]
  push_cast
  ring

lemma gaussian_lift (v w : H) (hv : (↑v : ℝ → ℂ) =ᵐ[volume] wave 1)
    (hw : (↑w : ℝ → ℂ) =ᵐ[volume] generator 0 2 (-2) (wave 1)) :
    w = Complex.I • v := by
  apply Lp.ext
  filter_upwards [hv, hw, Lp.coeFn_smul Complex.I v] with x hx hy hz
  rw [hy, gaussian_generator, hz]
  simp [hx, smul_eq_mul]

lemma gaussian_lift_ne (v : H) (hv : (↑v : ℝ → ℂ) =ᵐ[volume] wave 1) : v ≠ 0 := by
  intro h
  subst v
  have hf : ∀ᵐ x ∂(volume : Measure ℝ), wave 1 x = 0 := by
    filter_upwards [hv, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with x hx hy
    exact hx.symm.trans hy
  obtain ⟨x, hx⟩ := hf.exists
  simp [wave] at hx

lemma phase_deriv (t : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (s : ℂ)))
    ((-Complex.I) * Complex.exp (-Complex.I * (t : ℂ))) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  simpa [mul_comm] using (h.const_mul (-Complex.I)).cexp

lemma phase_end : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm, mul_neg, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

lemma ode (f : ℝ → H) (hf : ∀ t, HasDerivAt f (Complex.I • f t) t) :
    Complex.exp (-Complex.I * (Real.pi : ℂ)) • f Real.pi =
      Complex.exp (-Complex.I * (0 : ℝ)) • f 0 := by
  let g : ℝ → H := fun t => Complex.exp (-Complex.I * (t : ℂ)) • f t
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have hc : Complex.exp (-Complex.I * (t : ℂ)) * Complex.I +
        -Complex.I * Complex.exp (-Complex.I * (t : ℂ)) = 0 := by ring
    have hp := (phase_deriv t).fun_smul (hf t)
    rw [smul_smul, ← add_smul, hc, zero_smul] at hp
    exact hp
  exact is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) Real.pi 0

lemma orbit_deriv (ρ : G →* (H →L[ℂ] H)) (v : H)
    (h : HasDerivAt (fun s => ρ (rot s) v) (Complex.I • v) 0) (t : ℝ) :
    HasDerivAt (fun s => ρ (rot s) v) (Complex.I • ρ (rot t) v) t := by
  have hb : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hs : HasDerivAt (fun s => ρ (rot (s-t)) v) (Complex.I • v) t := by
    simpa [Function.comp_def] using h.scomp_of_eq t hb (sub_self t).symm
  let L := (ρ (rot t)).restrictScalars ℝ
  have hl : HasDerivAt (fun s => ρ (rot t) (ρ (rot (s-t)) v)) (Complex.I • ρ (rot t) v) t := by
    simpa [L, Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt t hs
  have he : (fun s : ℝ => ρ (rot t) (ρ (rot (s-t)) v)) = fun s => ρ (rot s) v := by
    funext s
    change (ρ (rot t) * ρ (rot (s-t))) v = ρ (rot s) v
    rw [← map_mul, ← rot_add, show t + (s - t) = s by ring]
  rwa [he] at hl

end OMA.S_mo_269865

open OMA.S_mo_269865 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269865.main) := by
  rintro ⟨ρ, _, _, h⟩
  obtain ⟨v, hv, hd⟩ := h 1
  obtain ⟨w, hw, hγ⟩ := hd 0 2 (-2)
  have h0 := hγ rot rot_zero (by simpa only [neg_zero] using rot_deriv)
  rw [gaussian_lift v w hv hw] at h0
  have he := ode (fun s => ρ (rot s) v) (orbit_deriv ρ v h0)
  rw [phase_end] at he
  have he' : -v = v := by simpa [rot_pi, rot_zero] using he
  have hz : (2 : ℂ) • v = 0 := by
    rw [two_smul]
    exact (congrArg (· + v) he'.symm).trans (neg_add_cancel v)
  exact gaussian_lift_ne v hv ((smul_eq_zero.mp hz).resolve_left (by norm_num))
