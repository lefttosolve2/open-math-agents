import OMAStatements.S_mo_330359
import Mathlib

open OMA.S_mo_330359 Topology

/-- The first derivative of `L`. -/
noncomputable def OMA.A330359 (x : ℝ) : ℝ := 1 + (Real.exp x * Real.log x + Real.exp x * x⁻¹)

/-- The second derivative of `L`. -/
noncomputable def OMA.B330359 (x : ℝ) : ℝ :=
  (Real.exp x * Real.log x + Real.exp x * x⁻¹) + (Real.exp x * x⁻¹ + Real.exp x * (-(x ^ 2)⁻¹))

theorem OMA.dL330359 (x : ℝ) (hx : 0 < x) : HasDerivAt L (OMA.A330359 x) x :=
  (hasDerivAt_id' x).add ((Real.hasDerivAt_exp x).mul (Real.hasDerivAt_log hx.ne'))

theorem OMA.dA330359 (x : ℝ) (hx : 0 < x) : HasDerivAt OMA.A330359 (OMA.B330359 x) x :=
  (((Real.hasDerivAt_exp x).mul (Real.hasDerivAt_log hx.ne')).add
    ((Real.hasDerivAt_exp x).mul (hasDerivAt_inv hx.ne'))).const_add 1

theorem OMA.odeL330359 (x : ℝ) (hx : 0 < x) :
    x * OMA.B330359 x - (2 * x - 1) * OMA.A330359 x + (x - 1) * L x = x ^ 2 - 3 * x + 1 := by
  unfold OMA.B330359 OMA.A330359 L
  have hx0 : x ≠ 0 := hx.ne'
  field_simp
  ring

theorem OMA.const330359 (k : ℝ → ℝ) (hk : ∀ x, 0 < x → HasDerivAt k 0 x) :
    ∀ x, 0 < x → k x = k 1 := fun x hx =>
  isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun y hy => (hk y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hk y hy).deriv) hx (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)

theorem OMA.fwd330359 (f f' f'' : ℝ → ℝ)
    (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x)
    (hode : ∀ x, 0 < x → x * f'' x - (2 * x - 1) * f' x + (x - 1) * f x = x ^ 2 - 3 * x + 1)
    (hf1 : f 1 = 1) (hf2 : f'' 1 = Real.exp 1) : ∀ x, 0 < x → f x = L x := by
  have hF : ∀ x, 0 < x → HasDerivAt (fun y => f y - L y) (f' x - OMA.A330359 x) x :=
    fun x hx => (hd x hx).1.sub (OMA.dL330359 x hx)
  have hF1 : ∀ x, 0 < x → HasDerivAt (fun y => f' y - OMA.A330359 y) (f'' x - OMA.B330359 x) x :=
    fun x hx => (hd x hx).2.sub (OMA.dA330359 x hx)
  have hodeF : ∀ x, 0 < x → x * (f'' x - OMA.B330359 x) - (2 * x - 1) * (f' x - OMA.A330359 x)
      + (x - 1) * (f x - L x) = 0 := by
    intro x hx
    linear_combination hode x hx - OMA.odeL330359 x hx
  have he : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    fun x => ((hasDerivAt_id' x).neg).exp
  have hk : ∀ x, 0 < x → HasDerivAt
      (fun y => y * Real.exp (-y) * ((f' y - OMA.A330359 y) - (f y - L y))) 0 x := by
    intro x hx
    refine ((((hasDerivAt_id' x).mul (he x)).mul ((hF1 x hx).sub (hF x hx)))).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    linear_combination (Real.exp (-x)) * hodeF x hx
  have hkc := OMA.const330359 _ hk
  have hL1 : L 1 = 1 := by simp [L]
  have hA1 : OMA.A330359 1 = 1 + Real.exp 1 := by simp [OMA.A330359]
  have hf'1 : f' 1 = Real.exp 1 + 1 := by
    have h1 := hode 1 one_pos
    rw [hf1, hf2] at h1
    norm_num at h1
    linarith
  have hFeq : ∀ x, 0 < x → f' x - OMA.A330359 x = f x - L x := by
    intro x hx
    have h1 := hkc x hx
    beta_reduce at h1
    rw [hf'1, hL1, hA1, hf1] at h1
    have h2 : x * Real.exp (-x) * ((f' x - OMA.A330359 x) - (f x - L x)) = 0 := by
      rw [h1]
      ring
    have h3 : x * Real.exp (-x) ≠ 0 := mul_ne_zero hx.ne' (Real.exp_pos _).ne'
    have h4 := (mul_eq_zero.1 h2).resolve_left h3
    linarith
  have hm : ∀ x, 0 < x → HasDerivAt (fun y => Real.exp (-y) * (f y - L y)) 0 x := by
    intro x hx
    refine ((he x).mul (hF x hx)).congr_deriv ?_
    try simp only [Pi.mul_apply, Pi.sub_apply]
    rw [hFeq x hx]
    ring
  have hmc := OMA.const330359 _ hm
  intro x hx
  have h1 := hmc x hx
  beta_reduce at h1
  rw [hf1, hL1] at h1
  have h2 : Real.exp (-x) * (f x - L x) = 0 := by
    rw [h1]
    ring
  have h3 := (mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne'
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_330359.main := by
  intro f f' f'' hd
  constructor
  · rintro ⟨hode, hf1, hf2⟩
    exact OMA.fwd330359 f f' f'' hd hode hf1 hf2
  · intro hfL
    have hev : ∀ x, 0 < x → f =ᶠ[𝓝 x] L := fun x hx =>
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) (fun y hy => hfL y hy)
    have hf' : ∀ x, 0 < x → f' x = OMA.A330359 x := fun x hx =>
      ((hd x hx).1.congr_of_eventuallyEq (hev x hx).symm).unique (OMA.dL330359 x hx)
    have hev1 : ∀ x, 0 < x → f' =ᶠ[𝓝 x] OMA.A330359 := fun x hx =>
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) (fun y hy => hf' y hy)
    have hf'' : ∀ x, 0 < x → f'' x = OMA.B330359 x := fun x hx =>
      ((hd x hx).2.congr_of_eventuallyEq (hev1 x hx).symm).unique (OMA.dA330359 x hx)
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · rw [hf'' x hx, hf' x hx, hfL x hx]
      exact OMA.odeL330359 x hx
    · rw [hfL 1 one_pos]
      simp [L]
    · rw [hf'' 1 one_pos]
      simp [OMA.B330359]
