import OMAStatements.S_mo_478077
import Mathlib

-- Problem: mo-478077
-- Upstream: https://mathoverflow.net/questions/478077
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_478077.main := by
  intro J _ p q c hq hp hsource hchart ha hbranch x
  let e := c x
  let F : ℂ × ℂ → ℂ × ℂ := e ∘ q
  let D := fderiv ℂ F x
  have hF : AnalyticAt ℂ F x := ha x
  have hD : HasFDerivAt F D x := hF.differentiableAt.hasFDerivAt
  have hnear : ∀ᶠ w in 𝓝 x, q w ∈ e.source :=
    hq.continuousAt (e.open_source.mem_nhds (hsource x))
  have hfirst : (fun w => (F w).1) =ᶠ[𝓝 x] Prod.fst := by
    filter_upwards [hnear] with w hw
    exact (hchart x (q w) hw).trans (hp w)
  have hfst : ∀ v, (D v).1 = v.1 := by
    have h := (hD.fst.congr_of_eventuallyEq hfirst.symm).fderiv
    rw [fderiv_fst] at h
    intro v
    exact (DFunLike.congr_fun h v).symm
  obtain ⟨b, hb, hleft⟩ := hbranch x
  let slice : ℂ → ℂ × ℂ := fun z => (x.1, z)
  have hslice : HasFDerivAt slice (ContinuousLinearMap.inr ℂ ℂ ℂ) x.2 :=
    (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
  have hsecond : HasFDerivAt (fun z => (F (slice z)).2)
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (D.comp (ContinuousLinearMap.inr ℂ ℂ ℂ))) x.2 :=
    (hD.comp x.2 hslice).snd
  let B := fderiv ℂ b (F x).2
  have hB : HasFDerivAt b B (F (slice x.2)).2 :=
    hb.differentiableAt.hasFDerivAt
  have hleftEq : (fun z => b (F (slice z)).2) =ᶠ[𝓝 x.2] id := hleft
  have hcomp := ((hB.comp x.2 hsecond).congr_of_eventuallyEq hleftEq.symm).fderiv
  rw [fderiv_id] at hcomp
  have hvert : ∀ z : ℂ, z = B ((D (0, z)).2) := by
    intro z
    exact DFunLike.congr_fun hcomp z
  have hinj : Function.Injective D := by
    intro v w hvw
    have h1 : v.1 = w.1 := by rw [← hfst v, ← hfst w, hvw]
    have hsub : v - w = (0, v.2 - w.2) := by
      ext <;> simp [h1]
    have hzero : D (0, v.2 - w.2) = 0 := by
      rw [← hsub, map_sub, hvw, sub_self]
    have h2 := hvert (v.2 - w.2)
    rw [hzero] at h2
    exact Prod.ext h1 (sub_eq_zero.mp (by simpa using h2))
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hinj
  refine ⟨⟨hinj, hsurj⟩, ?_⟩
  let I : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have hI : (I : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = D :=
    ContinuousLinearEquiv.coe_ofBijective ..
  have hstrict : HasStrictFDerivAt F (I : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) x := by
    rw [hI]
    exact hF.hasStrictFDerivAt
  let r := hstrict.toOpenPartialHomeomorph F
  have hx : x ∈ r.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hr : AnalyticAt ℂ r.symm (F x) := r.analyticAt_symm' hx hF hI.symm
  have he : q x ∈ e.source := hsource x
  have het : e (q x) ∈ e.target := e.map_source he
  refine ⟨r.symm ∘ e, ?_, ?_, ?_⟩
  · apply hr.congr
    filter_upwards [e.open_target.mem_nhds het] with z hz
    change r.symm z = r.symm (e (e.symm z))
    rw [e.right_inv hz]
  · exact r.eventually_left_inverse hx
  · have hrt : Tendsto r.symm (𝓝 (F x)) (𝓝 x) := r.tendsto_symm hx
    have hetend : Tendsto e (𝓝 (q x)) (𝓝 (F x)) := (e.continuousAt he).tendsto
    have hg : Tendsto (r.symm ∘ e) (𝓝 (q x)) (𝓝 x) := hrt.comp hetend
    filter_upwards [e.open_source.mem_nhds he, hg.eventually hnear,
      hetend.eventually (r.eventually_right_inverse' hx)] with y hy hgy hright
    apply e.injOn hgy hy
    exact hright
