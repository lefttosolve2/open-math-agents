import OMAStatements.S_mo_374823
import Mathlib

namespace OMA_W232

open Bundle Set Filter Topology
open scoped ContDiff Manifold

variable {B H E F : Type*}
  [TopologicalSpace H] [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (I : ModelWithCorners ℝ E H)
  (V : B → Type*) [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

theorem aux : ∀ [IsManifold I ∞ B] [ContMDiffVectorBundle ∞ F V I]
    (f : B → ℝ) (s : ∀ x, V x) (y : B)
    (hf : ContMDiffAt I 𝓘(ℝ) ∞ f y)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (s x)) y)
    (v : TangentSpace I y),
    mfderiv I (I.prod 𝓘(ℝ, F)) (fun x ↦ OMA.S_mo_374823.scale (f x) (TotalSpace.mk' F x (s x))) y v =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y) (mfderiv I 𝓘(ℝ) f y v) •
        mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ, F)) (fun a ↦ OMA.S_mo_374823.scale a (TotalSpace.mk' F y (s y)))
          (f y) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)).symm 1) +
      mfderiv (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) (OMA.S_mo_374823.scale (f y))
        (TotalSpace.mk' F y (s y))
        (mfderiv I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) y v) := by
  intro _ _ f s y hf hs v
  set S : B → TotalSpace F V := fun x ↦ TotalSpace.mk' F x (s x) with hSdef
  set p0 := S y with hp0
  set e := trivializationAt F V y with he
  set Ψ := extChartAt (I.prod 𝓘(ℝ, F)) p0 with hΨdef
  have hy : y ∈ e.baseSet := mem_baseSet_trivializationAt F V y
  have hΨ : ∀ q : TotalSpace F V, Ψ q = (extChartAt I y (e q).1, (e q).2) := by
    intro q
    rw [hΨdef, FiberBundle.extChartAt]
    rfl
  have hΨc : ∀ c : ℝ, extChartAt (I.prod 𝓘(ℝ, F)) (OMA.S_mo_374823.scale c p0) = Ψ := by
    intro c
    rw [hΨdef, FiberBundle.extChartAt, FiberBundle.extChartAt]
    rfl
  have hscale : ∀ (a : ℝ) (q : TotalSpace F V), q.proj ∈ e.baseSet →
      e (OMA.S_mo_374823.scale a q) = (q.proj, a • (e q).2) := by
    intro a q hq
    have h1 : (e (OMA.S_mo_374823.scale a q)).1 = q.proj := e.coe_fst' hq
    have h2 : (e (OMA.S_mo_374823.scale a q)).2 = a • (e q).2 := by
      have hl := e.coe_linearMapAt_of_mem (R := ℝ) hq
      have k1 : (e (OMA.S_mo_374823.scale a q)).2 = e.linearMapAt ℝ q.proj (a • q.2) := by
        rw [hl]; rfl
      have k2 : (e q).2 = e.linearMapAt ℝ q.proj q.2 := by
        rw [hl]
      rw [k1, k2, map_smul]
    exact Prod.ext h1 h2
  have hΨscale : ∀ (a : ℝ) (q : TotalSpace F V), q.proj ∈ e.baseSet →
      Ψ (OMA.S_mo_374823.scale a q) = ((Ψ q).1, a • (Ψ q).2) := by
    intro a q hq
    rw [hΨ, hΨ, hscale a q hq, e.coe_fst' hq]
  -- the basic derivatives
  have hSm : HasMFDerivAt I (I.prod 𝓘(ℝ, F)) S y (mfderiv I (I.prod 𝓘(ℝ, F)) S y) :=
    (hs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hfm : HasMFDerivAt I 𝓘(ℝ) f y (mfderiv I 𝓘(ℝ) f y) :=
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  set DS : E →L[ℝ] E × F := mfderiv I (I.prod 𝓘(ℝ, F)) S y with hDS
  set Df : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) f y with hDf
  set u0 := extChartAt I y y with hu0
  set ψ := (extChartAt I y).symm with hψ
  have hS2 : HasFDerivWithinAt (fun u => Ψ (S (ψ u))) DS (range I) u0 := hSm.2
  have hf2 : HasFDerivWithinAt (fun u => f (ψ u)) Df (range I) u0 := hfm.2
  have hev : ∀ᶠ u in 𝓝[range I] u0, ψ u ∈ e.baseSet :=
    mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds (e.open_baseSet.mem_nhds hy))
  have hψ0 : ψ u0 = y := (extChartAt I y).left_inv (mem_extChartAt_source y)
  set σ0 : F := (Ψ p0).2 with hσ0
  -- the scalar along the section
  have hcomb : HasFDerivWithinAt (fun u => ((Ψ (S (ψ u))).1, f (ψ u) • (Ψ (S (ψ u))).2))
      ((ContinuousLinearMap.fst ℝ E F ∘L DS).prod
        (f y • (ContinuousLinearMap.snd ℝ E F ∘L DS) + Df.smulRight σ0)) (range I) u0 := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := Ψ (S (ψ u0)))).comp_hasFDerivWithinAt u0 hS2
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := Ψ (S (ψ u0)))).comp_hasFDerivWithinAt u0 hS2
    have h3 := hf2.smul h2
    have h4 := h1.prodMk h3
    have hd : (f (ψ u0) • (ContinuousLinearMap.snd ℝ E F ∘L DS) +
        Df.smulRight ((Prod.snd ∘ fun u => Ψ (S (ψ u))) u0)) =
        (f y • (ContinuousLinearMap.snd ℝ E F ∘L DS) + Df.smulRight σ0) := by
      simp only [Function.comp_apply, hψ0]
      rfl
    rw [hd] at h4
    exact h4
  have hcontS : ContinuousAt (fun x => (e (S x)).2) y := by
    have := (FiberBundle.continuousAt_totalSpace F S).1 hs.continuousAt
    exact this.2
  have hL1 : HasMFDerivAt I (I.prod 𝓘(ℝ, F))
      (fun x ↦ OMA.S_mo_374823.scale (f x) (S x)) y
      ((ContinuousLinearMap.fst ℝ E F ∘L DS).prod
        (f y • (ContinuousLinearMap.snd ℝ E F ∘L DS) + Df.smulRight σ0)) := by
    refine ⟨?_, ?_⟩
    · rw [FiberBundle.continuousAt_totalSpace]
      refine ⟨continuousAt_id, ?_⟩
      have hc : ContinuousAt (fun x => f x • (e (S x)).2) y :=
        hf.continuousAt.smul hcontS
      apply hc.congr
      filter_upwards [e.open_baseSet.mem_nhds hy] with x hx
      exact (congrArg Prod.snd (hscale (f x) (S x) hx)).symm
    · apply hcomb.congr_of_eventuallyEq
      · filter_upwards [hev] with u hu
        show extChartAt (I.prod 𝓘(ℝ, F)) (OMA.S_mo_374823.scale (f y) p0)
          (OMA.S_mo_374823.scale (f (ψ u)) (S (ψ u))) = _
        rw [hΨc, hΨscale _ _ hu]
      · show extChartAt (I.prod 𝓘(ℝ, F)) (OMA.S_mo_374823.scale (f y) p0)
          (OMA.S_mo_374823.scale (f (ψ u0)) (S (ψ u0))) = _
        rw [hΨc, hΨscale _ _ (by rw [hψ0]; exact hy)]
  -- the map a ↦ scale a p0
  have hL3 : HasMFDerivAt 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun a ↦ OMA.S_mo_374823.scale a p0) (f y)
      ((0 : ℝ →L[ℝ] E).prod ((1 : ℝ →L[ℝ] ℝ).smulRight σ0)) := by
    have hfun : ∀ a : ℝ, Ψ (OMA.S_mo_374823.scale a p0) = ((Ψ p0).1, a • σ0) :=
      fun a => hΨscale a p0 hy
    refine ⟨?_, ?_⟩
    · rw [FiberBundle.continuousAt_totalSpace]
      refine ⟨continuousAt_const, ?_⟩
      have hc : Continuous (fun a : ℝ => a • (e p0).2) := continuous_id.smul continuous_const
      apply hc.continuousAt.congr
      filter_upwards with a
      exact (congrArg Prod.snd (hscale a p0 hy)).symm
    · have hd : HasFDerivAt (fun a : ℝ => ((Ψ p0).1, a • σ0))
          ((0 : ℝ →L[ℝ] E).prod ((1 : ℝ →L[ℝ] ℝ).smulRight σ0)) (f y) :=
        (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id (f y)).smul_const σ0)
      apply hd.hasFDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards with a
        show extChartAt (I.prod 𝓘(ℝ, F)) (OMA.S_mo_374823.scale (f y) p0)
          (OMA.S_mo_374823.scale a p0) = _
        rw [hΨc, hfun]
      · show extChartAt (I.prod 𝓘(ℝ, F)) (OMA.S_mo_374823.scale (f y) p0)
          (OMA.S_mo_374823.scale (f y) p0) = _
        rw [hΨc, hfun]
  -- the map scale c
  have hLc : HasMFDerivAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F))
      (OMA.S_mo_374823.scale (f y)) p0
      ((ContinuousLinearMap.fst ℝ E F).prod (f y • ContinuousLinearMap.snd ℝ E F)) := by
    have hproj : ∀ᶠ q in 𝓝 p0, q.proj ∈ e.baseSet :=
      (FiberBundle.continuous_proj F V).continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds hy)
    refine ⟨?_, ?_⟩
    · rw [FiberBundle.continuousAt_totalSpace]
      refine ⟨(FiberBundle.continuous_proj F V).continuousAt, ?_⟩
      have hid : ContinuousAt (fun q : TotalSpace F V => (e q).2) p0 :=
        ((FiberBundle.continuousAt_totalSpace F (fun q : TotalSpace F V => q) (x₀ := p0)).1
          continuousAt_id).2
      have hc : ContinuousAt (fun q : TotalSpace F V => f y • (e q).2) p0 :=
        continuousAt_const.smul hid
      apply hc.congr
      filter_upwards [hproj] with q hq
      exact (congrArg Prod.snd (hscale (f y) q hq)).symm
    · have hd := ((ContinuousLinearMap.fst ℝ E F).prod
          (f y • ContinuousLinearMap.snd ℝ E F)).hasFDerivAt (x := Ψ p0)
      apply hd.hasFDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards [extChartAt_target_mem_nhdsWithin (I := I.prod 𝓘(ℝ, F)) p0] with w hw
        have hsrc : Ψ.symm w ∈ Ψ.source := Ψ.map_target hw
        have key : ∀ q ∈ Ψ.source, q.proj ∈ e.baseSet := by
          rw [hΨdef, FiberBundle.extChartAt]
          intro q hq
          exact e.mem_source.1 hq.1
        have hb : (Ψ.symm w).proj ∈ e.baseSet := key _ hsrc
        show extChartAt (I.prod 𝓘(ℝ, F)) (OMA.S_mo_374823.scale (f y) p0)
          (OMA.S_mo_374823.scale (f y) (Ψ.symm w)) = _
        rw [hΨc, hΨscale _ _ hb, Ψ.right_inv hw]
        rfl
      · show extChartAt (I.prod 𝓘(ℝ, F)) (OMA.S_mo_374823.scale (f y) p0)
          (OMA.S_mo_374823.scale (f y) (Ψ.symm (Ψ p0))) = _
        rw [hΨc, Ψ.left_inv (mem_extChartAt_source p0), hΨscale _ _ hy]
        rfl
  rw [hL1.mfderiv, hL3.mfderiv, hLc.mfderiv]
  apply Prod.ext
  · show (DS v).1 = Df v • (0 : E) + (DS v).1
    simp
  · show f y • (DS v).2 + Df v • σ0 = Df v • ((1 : ℝ) • σ0) + f y • (DS v).2
    rw [one_smul, add_comm]

end OMA_W232

theorem OMA.solution : type_of% @OMA.S_mo_374823.main := @OMA_W232.aux

