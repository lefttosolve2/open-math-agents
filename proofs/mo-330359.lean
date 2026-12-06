import OMAStatements.S_mo_330359
import Mathlib

/-!
Proof that twice-differentiable solutions on `(0, ∞)` to
`x f'' - (2x - 1) f' + (x - 1) f = x^2 - 3x + 1` with `f(1) = 1` and `f''(1) = exp(1)`
are uniquely `L(x) = x + exp(x) log(x)`, using the integrating factor
`h(x) = x exp(-x) (g'(x) - g(x))` for `g = f - L`.
-/

open OMA.S_mo_330359

private noncomputable def L1 (x : ℝ) : ℝ :=
  1 + Real.exp x * Real.log x + Real.exp x / x

private noncomputable def L2 (x : ℝ) : ℝ :=
  Real.exp x * Real.log x + 2 * Real.exp x / x - Real.exp x / x ^ 2

private lemma hasDerivAt_L {x : ℝ} (hx : 0 < x) : HasDerivAt L (L1 x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => Real.exp t * Real.log t)
      (Real.exp x * Real.log x + Real.exp x * x⁻¹) x :=
    (Real.hasDerivAt_exp x).mul (Real.hasDerivAt_log hx.ne')
  refine (h1.add h2).congr_deriv ?_
  simp only [L1, div_eq_mul_inv]
  ring

private lemma hasDerivAt_L1 {x : ℝ} (hx : 0 < x) : HasDerivAt L1 (L2 x) x := by
  have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
  have h2 : HasDerivAt (fun t : ℝ => Real.exp t * Real.log t)
      (Real.exp x * Real.log x + Real.exp x * x⁻¹) x :=
    (Real.hasDerivAt_exp x).mul (Real.hasDerivAt_log hx.ne')
  have h3 : HasDerivAt (fun t : ℝ => Real.exp t / t)
      ((Real.exp x * x - Real.exp x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_exp x).div (hasDerivAt_id x) hx.ne'
  refine ((h1.add h2).add h3).congr_deriv ?_
  dsimp only [L2]
  field_simp [hx.ne']
  ring

private lemma L_ode {x : ℝ} (hx : 0 < x) :
    x * L2 x - (2 * x - 1) * L1 x + (x - 1) * L x = x ^ 2 - 3 * x + 1 := by
  dsimp only [L, L1, L2]
  field_simp [hx.ne']
  ring

private lemma eq_zero_of_hasDerivAt_zero {h : ℝ → ℝ}
    (hh : ∀ t, 0 < t → HasDerivAt h 0 t) (h1 : h 1 = 0) {x : ℝ} (hx : 0 < x) :
    h x = 0 := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hcont : ContinuousOn h (Set.Icc x 1) := fun t ht =>
      (hh t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo x 1, HasDerivAt h 0 t := fun t ht =>
      hh t (lt_trans hx ht.1)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hlt hcont hderiv
    have hne : (1 - x) ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have h0 : (h 1 - h x) / (1 - x) = 0 := hc.symm
    rw [div_eq_zero_iff] at h0
    rcases h0 with hdiff | hden
    · linarith
    · exact absurd hden hne
  · exact h1
  · have hcont : ContinuousOn h (Set.Icc 1 x) := fun t ht =>
      (hh t (lt_of_lt_of_le zero_lt_one ht.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo 1 x, HasDerivAt h 0 t := fun t ht =>
      hh t (lt_trans zero_lt_one ht.1)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hgt hcont hderiv
    have hne : (x - 1) ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have h0 : (h x - h 1) / (x - 1) = 0 := hc.symm
    rw [div_eq_zero_iff] at h0
    rcases h0 with hdiff | hden
    · linarith
    · exact absurd hden hne

theorem OMA.solution : type_of% @OMA.S_mo_330359.main := by
  intro f f' f'' hf
  constructor
  · rintro ⟨hode, hf1, hf1''⟩ x hx
    let g : ℝ → ℝ := fun t => f t - L t
    let g' : ℝ → ℝ := fun t => f' t - L1 t
    let g'' : ℝ → ℝ := fun t => f'' t - L2 t
    have hg_deriv : ∀ t, 0 < t → HasDerivAt g (g' t) t := fun t ht =>
      (hf t ht).1.sub (hasDerivAt_L ht)
    have hg'_deriv : ∀ t, 0 < t → HasDerivAt g' (g'' t) t := fun t ht =>
      (hf t ht).2.sub (hasDerivAt_L1 ht)
    have hg_ode : ∀ t, 0 < t →
        t * g'' t - (2 * t - 1) * g' t + (t - 1) * g t = 0 := by
      intro t ht
      have h1 := hode t ht
      have h2 := L_ode ht
      dsimp only [g, g', g'']
      linarith
    have hg1 : g 1 = 0 := by simp [g, L, hf1]
    have hg1'' : g'' 1 = 0 := by
      simp [g'', L2, hf1'']
      ring
    have hg1' : g' 1 = 0 := by
      have h1 := hg_ode 1 zero_lt_one
      linarith
    let h : ℝ → ℝ := fun t => t * Real.exp (-t) * (g' t - g t)
    have hh_deriv : ∀ t, 0 < t → HasDerivAt h 0 t := by
      intro t ht
      have hexp : HasDerivAt (fun s : ℝ => s * Real.exp (-s))
          (1 * Real.exp (-t) + t * (Real.exp (-t) * (-1))) t :=
        (hasDerivAt_id t).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
      have hdiff : HasDerivAt (fun s : ℝ => g' s - g s) (g'' t - g' t) t :=
        (hg'_deriv t ht).sub (hg_deriv t ht)
      refine (hexp.mul hdiff).congr_deriv ?_
      have hode_t := hg_ode t ht
      have heq : t * g'' t - (2 * t - 1) * g' t + (t - 1) * g t =
          (1 - t) * (g' t - g t) + t * (g'' t - g' t) := by ring
      calc
        (1 * Real.exp (-t) + t * (Real.exp (-t) * (-1))) * (g' t - g t) +
            t * Real.exp (-t) * (g'' t - g' t)
            = Real.exp (-t) * ((1 - t) * (g' t - g t) + t * (g'' t - g' t)) := by ring
        _ = Real.exp (-t) * 0 := by rw [← heq, hode_t]
        _ = 0 := mul_zero _
    have hh1 : h 1 = 0 := by simp [h, hg1, hg1']
    have hh0 : ∀ t, 0 < t → h t = 0 := fun t ht =>
      eq_zero_of_hasDerivAt_zero hh_deriv hh1 ht
    let u : ℝ → ℝ := fun t => Real.exp (-t) * g t
    have hu_deriv : ∀ t, 0 < t → HasDerivAt u 0 t := by
      intro t ht
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      refine (hexp.mul (hg_deriv t ht)).congr_deriv ?_
      have hht : t * Real.exp (-t) * (g' t - g t) = 0 := hh0 t ht
      have hne : t ≠ 0 := ht.ne'
      have hprod : Real.exp (-t) * (g' t - g t) = 0 := by
        rcases mul_eq_zero.mp hht with h1' | h2'
        · rcases mul_eq_zero.mp h1' with ht0 | hexp0
          · exact absurd ht0 hne
          · exact absurd hexp0 (Real.exp_ne_zero _)
        · rw [h2', mul_zero]
      calc
        Real.exp (-t) * (-1) * g t + Real.exp (-t) * g' t
            = Real.exp (-t) * (g' t - g t) := by ring
        _ = 0 := hprod
    have hu1 : u 1 = 0 := by simp [u, hg1]
    have hu0 : u x = 0 := eq_zero_of_hasDerivAt_zero hu_deriv hu1 hx
    have hg0 : g x = 0 := by
      rcases mul_eq_zero.mp hu0 with hexp0 | gx0
      · exact absurd hexp0 (Real.exp_ne_zero _)
      · exact gx0
    exact sub_eq_zero.mp hg0
  · intro heq
    have hf' : ∀ x, 0 < x → f' x = L1 x := fun x hx => by
      have hev : f =ᶠ[nhds x] L :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) heq
      exact (hf x hx).1.unique ((hasDerivAt_L hx).congr_of_eventuallyEq hev)
    have hf'' : ∀ x, 0 < x → f'' x = L2 x := fun x hx => by
      have hev : f' =ᶠ[nhds x] L1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) hf'
      exact (hf x hx).2.unique ((hasDerivAt_L1 hx).congr_of_eventuallyEq hev)
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · rw [heq x hx, hf' x hx, hf'' x hx]
      exact L_ode hx
    · simp [heq 1 zero_lt_one, L]
    · simp [hf'' 1 zero_lt_one, L2]
      ring
