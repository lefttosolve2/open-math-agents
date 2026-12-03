import OMAStatements.S_mo_317021
import Mathlib

namespace OMA.P_mo_317021

open MeasureTheory Set

/-- Uniqueness for the exponential-kernel Volterra integral equation on `(0, 1]`.

Dividing by `c ≠ 0` and setting `F t = ∫ s in 0..t, exp (-b * s) * f s` and
`G t = ∫ s in 0..t, exp (b * s)`, the equation reads `f t * G t + exp (b * t) * F t = 0`
for all `t ∈ (0, 1]`. Since `G t > 0` on `(0, 1]`, we obtain `f t = -exp (b * t) * F t / G t`,
which is continuous on `(0, 1]`. By the Fundamental Theorem of Calculus,
`F' t = exp (-b * t) * f t = -F t / G t` on `(0, 1)`, so
`(F t ^ 2)' = -2 * F t ^ 2 / G t ≤ 0`. Hence `F t ^ 2` is antitone on `[0, 1]`, and since
`F 0 = 0`, we deduce `F t = 0` on `[0, 1]` and therefore `f t = 0` on `(0, 1]`. -/
theorem solution :
    ∀ (c b : ℝ) (f : ℝ → ℝ), c ≠ 0 → Measurable f →
      IntervalIntegrable f volume 0 1 →
      (∀ t ∈ Ioc (0 : ℝ) 1,
        f t * (∫ s in (0 : ℝ)..t, c * Real.exp (b * s)) +
          (∫ s in (0 : ℝ)..t, c * Real.exp (b * (t - s)) * f s) = 0) →
      ∀ t ∈ Ioc (0 : ℝ) 1, f t = 0 := by
  intro c b f hc hf_meas hf_int heq
  -- Define `g s = exp (-b * s) * f s`, `F t = ∫ s in 0..t, g s`, `G t = ∫ s in 0..t, exp (b * s)`.
  let g : ℝ → ℝ := fun s => Real.exp (-(b * s)) * f s
  let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
  let G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Real.exp (b * s)
  -- `g` is interval integrable on `[0, 1]` since `exp (-b * ·)` is continuous and `f` is integrable.
  have hg_int : IntervalIntegrable g volume 0 1 := by
    have hcont : ContinuousOn (fun s : ℝ => Real.exp (-(b * s))) (uIcc 0 1) := by
      fun_prop
    exact hf_int.continuousOn_mul hcont
  -- `G t > 0` for all `t > 0`.
  have hG_pos : ∀ t : ℝ, 0 < t → 0 < G t := by
    intro t ht
    dsimp only [G]
    exact intervalIntegral.integral_pos ht (by fun_prop) (fun s _ => le_of_lt (Real.exp_pos _))
      ⟨0, ⟨le_refl 0, le_of_lt ht⟩, Real.exp_pos _⟩
  -- Rewrite the Volterra equation as `f t * G t + exp (b * t) * F t = 0` for all `t ∈ (0, 1]`.
  have hrel : ∀ t ∈ Ioc (0 : ℝ) 1, f t * G t + Real.exp (b * t) * F t = 0 := by
    intro t ht
    have h := heq t ht
    have h1 : (∫ s in (0 : ℝ)..t, c * Real.exp (b * s)) = c * G t := by
      dsimp only [G]
      exact intervalIntegral.integral_const_mul c (fun s => Real.exp (b * s))
    have h2 : (∫ s in (0 : ℝ)..t, c * Real.exp (b * (t - s)) * f s) =
        c * Real.exp (b * t) * F t := by
      have hfun : (fun s : ℝ => c * Real.exp (b * (t - s)) * f s) =
          (fun s : ℝ => (c * Real.exp (b * t)) * g s) := by
        ext s
        dsimp only [g]
        rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
    rw [h1, h2] at h
    have hfac : c * (f t * G t + Real.exp (b * t) * F t) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left hc
  -- Express `f t` explicitly in terms of `F t` and `G t` on `(0, 1]`.
  have hf_eq : ∀ t ∈ Ioc (0 : ℝ) 1, f t = -(Real.exp (b * t) * F t) / G t := by
    intro t ht
    have hGne : G t ≠ 0 := ne_of_gt (hG_pos t ht.1)
    have hr := hrel t ht
    rw [eq_div_iff hGne]
    linarith
  -- `F` and `G` are continuous on `[0, 1]`.
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hg_int (by norm_num : (0 : ℝ) ∈ uIcc 0 1)
    simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h
  have hG_cont : ContinuousOn G (Icc 0 1) := by
    have hcont : IntervalIntegrable (fun s : ℝ => Real.exp (b * s)) volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ => Real.exp (b * s)).intervalIntegrable 0 1
    have h := intervalIntegral.continuousOn_primitive_interval' hcont (by norm_num : (0 : ℝ) ∈ uIcc 0 1)
    simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h
  -- Therefore `g` is continuous at every `t ∈ (0, 1)`.
  have hg_contAt : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt g t := by
    intro t ht
    have hrhs_cont : ContinuousAt (fun x => -(F x) / G x) t := by
      have hFAt : ContinuousAt F t := hF_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hGAt : ContinuousAt G t := hG_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
      exact hFAt.neg.div hGAt (ne_of_gt (hG_pos t ht.1))
    have hagree : g =ᶠ[nhds t] (fun x => -(F x) / G x) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      dsimp only [g]
      rw [hf_eq x ⟨hx.1, le_of_lt hx.2⟩]
      have hcancel : Real.exp (-(b * x)) * Real.exp (b * x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc Real.exp (-(b * x)) * (-(Real.exp (b * x) * F x) / G x)
          = -((Real.exp (-(b * x)) * Real.exp (b * x)) * F x) / G x := by ring
        _ = -(F x) / G x := by rw [hcancel, one_mul]
    exact hrhs_cont.congr hagree.symm
  -- By FTC, `F` has derivative `-F t / G t` at every `t ∈ (0, 1)`.
  have hg_meas : Measurable g :=
    (by fun_prop : Measurable fun s : ℝ => Real.exp (-(b * s))).mul hf_meas
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (-(F t) / G t) t := by
    intro t ht
    have h0_mem : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le (by norm_num)]; exact ⟨le_refl 0, by norm_num⟩
    have ht_mem : t ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le (by norm_num)]; exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hsub : IntervalIntegrable g volume 0 t :=
      hg_int.mono_set (uIcc_subset_uIcc h0_mem ht_mem)
    have hftc : HasDerivAt F (g t) t :=
      intervalIntegral.integral_hasDerivAt_right hsub
        hg_meas.stronglyMeasurable.stronglyMeasurableAtFilter (hg_contAt t ht)
    have hgt : g t = -(F t) / G t := by
      dsimp only [g]
      rw [hf_eq t ⟨ht.1, le_of_lt ht.2⟩]
      have hcancel : Real.exp (-(b * t)) * Real.exp (b * t) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc Real.exp (-(b * t)) * (-(Real.exp (b * t) * F t) / G t)
          = -((Real.exp (-(b * t)) * Real.exp (b * t)) * F t) / G t := by ring
        _ = -(F t) / G t := by rw [hcancel, one_mul]
    rwa [hgt] at hftc
  -- Hence `H t = (F t)^2` is continuous on `[0, 1]` and has nonpositive derivative on `(0, 1)`.
  have hH_anti : AntitoneOn (fun t => F t ^ 2) (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact hF_cont.pow 2
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hF_deriv t ht).pow 2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd := (hF_deriv t ht).fun_pow 2
      rw [hd.deriv]
      have hGgt : 0 < G t := hG_pos t ht.1
      have hsq : 0 ≤ F t ^ 2 := sq_nonneg (F t)
      have heq' : ((2 : ℕ) : ℝ) * F t ^ (2 - 1) * (-(F t) / G t) = -(2 * F t ^ 2 / G t) := by
        norm_num; ring
      rw [heq']
      exact neg_nonpos.mpr (div_nonneg (by linarith) (le_of_lt hGgt))
  -- Therefore `F t = 0` for all `t ∈ (0, 1]`, and hence `f t = 0` for all `t ∈ (0, 1]`.
  intro t ht
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hle : F t ^ 2 ≤ F 0 ^ 2 :=
    hH_anti ⟨le_refl 0, by norm_num⟩ ⟨le_of_lt ht.1, ht.2⟩ (le_of_lt ht.1)
  rw [hF0, zero_pow (by norm_num)] at hle
  have hFt : F t = 0 := by nlinarith [sq_nonneg (F t)]
  rw [hf_eq t ht, hFt, mul_zero, neg_zero, zero_div]

end OMA.P_mo_317021

theorem OMA.solution : type_of% @OMA.S_mo_317021.main :=
  OMA.P_mo_317021.solution
