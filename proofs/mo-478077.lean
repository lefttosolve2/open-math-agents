-- Upstream: statements/mo-478077.lean (declaration OMA.S_mo_478077.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_478077
import Mathlib

open Filter Topology
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_478077.main := by
  intro J _ p q c hq hpq hsrc hc1 han hb x
  obtain ⟨x1, x2⟩ := x
  set e := c (x1, x2) with he
  set φ : ℂ × ℂ → ℂ × ℂ := e ∘ q with hφ
  have hA : AnalyticAt ℂ φ (x1, x2) := han (x1, x2)
  have hsrc0 : q (x1, x2) ∈ e.source := hsrc (x1, x2)
  have hS : ∀ᶠ w in 𝓝 (x1, x2), q w ∈ e.source :=
    hq.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc0)
  have hfst : (fun w => (φ w).1) =ᶠ[𝓝 (x1, x2)] fun w => w.1 := by
    filter_upwards [hS] with w hw
    exact (hc1 _ _ hw).trans (hpq w)
  set φ' := fderiv ℂ φ (x1, x2) with hφ'
  have hD : HasFDerivAt φ φ' (x1, x2) := hA.differentiableAt.hasFDerivAt
  have h1 : ∀ v, (φ' v).1 = v.1 := by
    intro v
    have a1 : HasFDerivAt (fun w => (φ w).1) ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp φ') (x1, x2) :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp _ hD
    have a2 : HasFDerivAt (fun w => (φ w).1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (x1, x2) :=
      hasFDerivAt_fst.congr_of_eventuallyEq hfst
    have := a1.unique a2
    exact congrArg (fun L => L v) this
  set ψ : ℂ → ℂ := fun z => (φ (x1, z)).2 with hψ
  have hι : HasDerivAt (fun z : ℂ => (x1, z)) ((0 : ℂ), (1 : ℂ)) x2 :=
    (hasDerivAt_const x2 x1).prodMk (hasDerivAt_id x2)
  have hψd : HasDerivAt ψ (φ' (0, 1)).2 x2 := by
    have := hD.comp_hasDerivAt x2 hι
    exact (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x2 this
  obtain ⟨bb, hbA, hbe⟩ := hb (x1, x2)
  have hbd : HasDerivAt bb (deriv bb (ψ x2)) (ψ x2) := hbA.differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (bb ∘ ψ) (deriv bb (ψ x2) * (φ' (0, 1)).2) x2 := hbd.comp x2 hψd
  have hid : HasDerivAt (bb ∘ ψ) 1 x2 := (hasDerivAt_id x2).congr_of_eventuallyEq (by
    filter_upwards [hbe] with z hz
    exact hz)
  have hne : (φ' (0, 1)).2 ≠ 0 := by
    intro h0
    have := hcomp.unique hid
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have hinj : Function.Injective φ' := by
    intro v w hvw
    have hl : φ' (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have e1 : (v - w).1 = 0 := by rw [← h1, hl]; rfl
    have hvw' : v - w = (v - w).2 • ((0 : ℂ), (1 : ℂ)) := by
      refine Prod.ext ?_ ?_
      · simp [e1]
      · simp
    have e2 : (v - w).2 * (φ' (0, 1)).2 = 0 := by
      have := congrArg Prod.snd hl
      rw [hvw', map_smul] at this
      simpa using this
    have e3 : (v - w).2 = 0 := (mul_eq_zero.1 e2).resolve_right hne
    exact sub_eq_zero.1 (Prod.ext e1 e3)
  have hbij : Function.Bijective φ' :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (φ' : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ))).1 hinj⟩
  refine ⟨hbij, ?_⟩
  set E' : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    (LinearEquiv.ofBijective (φ' : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) hbij).toContinuousLinearEquiv with hE'
  have hE'c : (E' : ℂ × ℂ →L[ℂ] ℂ × ℂ) = φ' := ContinuousLinearMap.ext fun v => rfl
  have hD' : HasFDerivAt φ (E' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (x1, x2) := by rw [hE'c]; exact hD
  have hcd : ContDiffAt ℂ ω φ (x1, x2) := hA.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set L := hcd.localInverse hD' hn with hL
  have hst : HasStrictFDerivAt φ (E' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (x1, x2) := hcd.hasStrictFDerivAt' hD' hn
  have hLdef : L = hst.localInverse φ E' (x1, x2) := rfl
  have hLan : AnalyticAt ℂ L (φ (x1, x2)) := (hcd.to_localInverse hD' hn).analyticAt
  have hleft := hst.eventually_left_inverse
  have hright := hst.eventually_right_inverse
  have hLc := hst.localInverse_continuousAt
  rw [← hLdef] at hleft hright hLc
  refine ⟨fun y => L (e y), ?_, ?_, ?_⟩
  · apply hLan.congr
    filter_upwards [e.open_target.mem_nhds (e.map_source hsrc0)] with y hy
    simp only [Function.comp, e.right_inv hy]
  · filter_upwards [hleft] with w hw
    exact hw
  · have hLx : L (φ (x1, x2)) = (x1, x2) := hleft.self_of_nhds
    have hec : ContinuousAt e (q (x1, x2)) := e.continuousAt hsrc0
    have t1 : Tendsto (fun y => e y) (𝓝 (q (x1, x2))) (𝓝 (φ (x1, x2))) := hec
    have t2 : Tendsto (fun y => q (L (e y))) (𝓝 (q (x1, x2))) (𝓝 (q (x1, x2))) := by
      have := hLc.tendsto.comp t1
      rw [hLx] at this
      exact hq.continuousAt.tendsto.comp this
    filter_upwards [e.open_source.mem_nhds hsrc0, t1.eventually hright,
      t2.eventually (e.open_source.mem_nhds hsrc0)] with y hy hr hs
    exact e.injOn hs hy hr
