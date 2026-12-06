import OMAStatements.S_mo_303349
import Mathlib

/-!
# Proof of mo-303349

Proves that `f (z^2, z^3) = z` on the cuspidal cubic `Cusp` is continuous everywhere
and locally extends to the holomorphic function `v / u` away from `(0, 0)`, yet has
no holomorphic ambient extension at `(0, 0)` since `d/dt F(t^2, t^3)|_{t=0} = 0 ≠ 1`.
-/

open OMA.S_mo_303349

private noncomputable def cuspF (p : Cusp) : ℂ :=
  if p.val.1 = 0 then 0 else p.val.2 / p.val.1

private lemma cuspF_param (z : ℂ) : cuspF ⟨param z, z, rfl⟩ = z := by
  unfold cuspF param
  by_cases hz : z = 0
  · simp [hz]
  · have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
    simp only [hz2, ↓reduceIte]
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_303349.main := by
  refine ⟨cuspF, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro p
    rcases eq_or_ne p origin with rfl | hp
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (ε ^ 2) 1, by positivity, fun q hq => ?_⟩
      obtain ⟨z, hz⟩ := q.2
      have hq' : q = ⟨param z, z, rfl⟩ := Subtype.ext hz.symm
      rw [hq', cuspF_param]
      have horg : cuspF origin = 0 := by simp [cuspF, origin]
      rw [horg, Complex.dist_eq, sub_zero]
      rw [Subtype.dist_eq] at hq
      have hz2_lt : ‖z ^ 2‖ < ε ^ 2 := by
        have h1 : ‖z ^ 2‖ ≤ dist q.val origin.val := by
          rw [← hz, Prod.dist_eq]
          simp [origin, param]
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le hq (min_le_left _ _))
      rw [norm_pow] at hz2_lt
      nlinarith [norm_nonneg z]
    · have hp1 : p.val.1 ≠ 0 := by
        obtain ⟨z, hz⟩ := p.2
        intro h0
        apply hp
        apply Subtype.ext
        have hz2 : z ^ 2 = 0 := by
          have := congrArg Prod.fst hz
          simpa [param, h0] using this
        have hz0 : z = 0 := sq_eq_zero_iff.mp hz2
        rw [← hz, hz0]
        simp [origin, param]
      have hcont : ContinuousAt (fun x : ℂ × ℂ => x.2 / x.1) p.val :=
        continuousAt_snd.div continuousAt_fst hp1
      have hcont_sub : ContinuousAt (fun q : Cusp => q.val.2 / q.val.1) p :=
        hcont.comp continuousAt_subtype_val
      have hev : ∀ᶠ q in nhds p, cuspF q = q.val.2 / q.val.1 := by
        have hopen : IsOpen {q : Cusp | q.val.1 ≠ 0} :=
          isOpen_ne.preimage (continuous_fst.comp continuous_subtype_val)
        filter_upwards [hopen.mem_nhds hp1] with q hq
        simp [cuspF, hq]
      exact hcont_sub.congr_of_eventuallyEq hev
  · intro p hp
    have hp1 : p.val.1 ≠ 0 := by
      obtain ⟨z, hz⟩ := p.2
      intro h0
      apply hp
      apply Subtype.ext
      have hz2 : z ^ 2 = 0 := by
        have := congrArg Prod.fst hz
        simpa [param, h0] using this
      have hz0 : z = 0 := sq_eq_zero_iff.mp hz2
      rw [← hz, hz0]
      simp [origin, param]
    refine ⟨{x : ℂ × ℂ | x.1 ≠ 0}, fun x => x.2 / x.1, isOpen_ne.preimage continuous_fst, hp1,
      ?_, fun q hq => by simp [cuspF, show q.val.1 ≠ 0 from hq]⟩
    have hfun : (fun p : ℂ × ℂ => p.2 / p.1) = fun p : ℂ × ℂ => p.2 * p.1⁻¹ := by
      ext p; exact div_eq_mul_inv _ _
    rw [hfun]
    intro x hx
    have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.2) x := differentiableAt_snd
    have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.1) x := differentiableAt_fst
    exact (h1.mul (h2.inv (show x.1 ≠ 0 from hx))).differentiableWithinAt
  · rintro ⟨U, F, hU, h0U, hF, hmatch⟩
    have hF_at : DifferentiableAt ℂ F (0, 0) :=
      hF.differentiableAt (hU.mem_nhds (by simpa [origin, param] using h0U))
    have hparam : HasDerivAt (fun t : ℂ => (t ^ 2, t ^ 3)) (0, 0) 0 := by
      have h2 : HasDerivAt (fun t : ℂ => t ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℂ))
      have h3 : HasDerivAt (fun t : ℂ => t ^ 3) 0 0 := by
        simpa using (hasDerivAt_pow 3 (0 : ℂ))
      exact h2.prodMk h3
    have hF_at' : HasFDerivAt F (fderiv ℂ F (0, 0)) ((0 : ℂ) ^ 2, (0 : ℂ) ^ 3) := by
      simpa using hF_at.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℂ => F (t ^ 2, t ^ 3)) 0 0 := by
      have h0 := hF_at'.comp_hasDerivAt 0 hparam
      change HasDerivAt (fun t : ℂ => F (t ^ 2, t ^ 3)) ((fderiv ℂ F (0, 0)) (0 : ℂ × ℂ)) 0 at h0
      rwa [ContinuousLinearMap.map_zero] at h0
    have hev : (fun t : ℂ => F (t ^ 2, t ^ 3)) =ᶠ[nhds (0 : ℂ)] id := by
      have hcont_p : ContinuousAt param 0 :=
        ((continuous_pow 2).prodMk (continuous_pow 3)).continuousAt
      have hmem : (0 : ℂ) ∈ param ⁻¹' U := by simpa [origin, param] using h0U
      filter_upwards [hcont_p.preimage_mem_nhds (hU.mem_nhds hmem)] with t ht
      exact (hmatch ⟨param t, t, rfl⟩ ht).trans (cuspF_param t)
    have h1 : HasDerivAt (fun t : ℂ => F (t ^ 2, t ^ 3)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hev
    have h01 : (0 : ℂ) = 1 := hcomp.unique h1
    norm_num at h01
