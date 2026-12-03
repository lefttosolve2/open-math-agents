import OMAStatements.S_mo_303349
import Mathlib

open Filter Topology

namespace OMA.Aux303349

open OMA.S_mo_303349

lemma f_param (w : ℂ) : (param w).2 / (param w).1 = w := by
  by_cases hw : w = 0
  · subst hw
    simp [param]
  · show w ^ 3 / w ^ 2 = w
    rw [div_eq_iff (pow_ne_zero 2 hw)]
    ring

end OMA.Aux303349

open OMA.S_mo_303349 OMA.Aux303349 in
theorem OMA.solution : type_of% @OMA.S_mo_303349.main := by
  refine ⟨fun p => p.val.2 / p.val.1, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.val.1 = 0
    · have hfp : p.val.2 / p.val.1 = 0 := by rw [hp, div_zero]
      show Tendsto (fun q : Cusp => q.val.2 / q.val.1) (𝓝 p) (𝓝 (p.val.2 / p.val.1))
      rw [hfp]
      apply squeeze_zero_norm (a := fun q : Cusp => Real.sqrt ‖q.val.1‖)
      · intro q
        show ‖q.val.2 / q.val.1‖ ≤ Real.sqrt ‖q.val.1‖
        obtain ⟨w, hw⟩ := q.2
        rw [← hw, f_param w]
        have h1 : (param w).1 = w ^ 2 := rfl
        rw [h1, norm_pow, Real.sqrt_sq (norm_nonneg w)]
      · have hc : Continuous (fun q : Cusp => Real.sqrt ‖q.val.1‖) :=
          Real.continuous_sqrt.comp
            (continuous_norm.comp (continuous_fst.comp continuous_subtype_val))
        have h0 := hc.tendsto p
        simp only [hp, norm_zero, Real.sqrt_zero] at h0
        exact h0
    · exact ((continuous_snd.comp continuous_subtype_val).continuousAt).div
        ((continuous_fst.comp continuous_subtype_val).continuousAt) hp
  · intro p hp
    refine ⟨{x : ℂ × ℂ | x.1 ≠ 0}, fun x => x.2 / x.1, ?_, ?_, ?_, fun q _ => rfl⟩
    · exact isOpen_ne_fun continuous_fst continuous_const
    · intro h1
      apply hp
      obtain ⟨w, hw⟩ := p.2
      apply Subtype.ext
      show p.val = ((0 : ℂ), (0 : ℂ))
      have h1' : p.val.1 = 0 := h1
      rw [← hw] at h1' ⊢
      have h2 : w ^ 2 = 0 := h1'
      have hw0 : w = 0 := (pow_eq_zero_iff (by norm_num)).mp h2
      subst hw0
      simp [param]
    · intro x hx
      have h1 : DifferentiableAt ℂ (fun y : ℂ × ℂ => y.2) x := differentiableAt_snd
      have h2 : DifferentiableAt ℂ (fun y : ℂ × ℂ => y.1) x := differentiableAt_fst
      have he : (fun y : ℂ × ℂ => y.2 / y.1) = fun y => y.2 * (y.1)⁻¹ := by
        funext y
        rw [div_eq_mul_inv]
      rw [he]
      exact (h1.mul (h2.inv hx)).differentiableWithinAt
  · rintro ⟨U, F, hU, h0, hF, hq⟩
    have hp0 : param 0 = ((0 : ℂ), (0 : ℂ)) := by simp [param]
    have h0' : param 0 ∈ U := by
      rw [hp0]
      exact h0
    have hFd : DifferentiableAt ℂ F (param 0) := hF.differentiableAt (hU.mem_nhds h0')
    have hγ : HasDerivAt param ((0 : ℂ), (0 : ℂ)) 0 :=
      ((hasDerivAt_pow 2 (0 : ℂ)).prodMk (hasDerivAt_pow 3 (0 : ℂ))).congr_deriv (by simp)
    have hcont : Continuous param := (continuous_pow 2).prodMk (continuous_pow 3)
    have hev : (F ∘ param) =ᶠ[𝓝 (0 : ℂ)] id := by
      have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), param z ∈ U :=
        hcont.continuousAt.eventually_mem (hU.mem_nhds h0')
      filter_upwards [h1] with z hz
      show F (param z) = z
      have h2 := hq ⟨param z, Set.mem_range_self z⟩ hz
      rw [h2]
      exact f_param z
    have hd1 : HasDerivAt (F ∘ param) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hev
    have hd0 := hFd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hγ
    have h3 := hd1.unique hd0
    rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, map_zero] at h3
    exact one_ne_zero h3
