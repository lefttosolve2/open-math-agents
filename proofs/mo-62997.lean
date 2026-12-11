import OMAStatements.S_mo_62997
import Mathlib

-- Problem: mo-62997
-- Upstream: https://mathoverflow.net/questions/62997
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_62997

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

variable {B F G : Type*} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [ChartedSpace G B] [IsManifold (𝓘(ℝ, G)) ∞ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E (𝓘(ℝ, G))]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]

theorem exists_frame (e : Trivialization F (TotalSpace.proj (F := F) (E := E)))
    [e.IsLinear ℝ] (he : e.baseSet = univ) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, G); F →L[ℝ] F, fun x : B => F →L[ℝ] E x⟯,
      ∀ x, (s x).IsInvertible := by
  classical
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace G B
  have he' (x : B) : x ∈ e.baseSet := by simp [he]
  have heS : e.source = univ := by rw [e.source_eq, he, preimage_univ]
  let L (x : B) : (F →L[ℝ] E x) →ₗ[ℝ] (F →L[ℝ] F) :=
    { toFun := fun A => (e.continuousLinearMapAt ℝ x).comp A
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let t (x : B) := L x ⁻¹' Metric.ball (1 : F →L[ℝ] F) 1
  have ht (x : B) : Convex ℝ (t x) := (convex_ball _ _).linear_preimage _
  have hloc (x : B) :
      ∃ U ∈ 𝓝 x, ∃ s : (y : B) → F →L[ℝ] E y,
        ContMDiffOn (𝓘(ℝ, G)) ((𝓘(ℝ, G)).prod (𝓘(ℝ, F →L[ℝ] F))) ∞
          (fun y => TotalSpace.mk' (F →L[ℝ] F) y (s y)) U ∧
          ∀ y ∈ U, s y ∈ t y := by
    let p := trivializationAt F E x
    have hp : x ∈ p.baseSet := mem_baseSet_trivializationAt _ _ _
    let C := (p.continuousLinearMapAt ℝ x).comp (e.symmL ℝ x)
    let s (y : B) : F →L[ℝ] E y := (p.symmL ℝ y).comp C
    have hcoord : ContinuousAt (fun y => L y (s y)) x := by
      apply continuousAt_clm_apply.mpr
      intro v
      have hinv : ContinuousAt (fun y : B => p.toOpenPartialHomeomorph.symm (y, C v)) x := by
        have hpair : ContinuousAt (fun y : B => (y, C v)) x :=
          continuousAt_id.prodMk continuousAt_const
        apply (p.toOpenPartialHomeomorph.continuousOn_symm.continuousAt ?_).comp hpair
        exact p.open_target.mem_nhds (by rw [p.target_eq]; exact ⟨hp, mem_univ _⟩)
      have hc : ContinuousAt (fun y : B => (e (p.toOpenPartialHomeomorph.symm (y, C v))).2) x :=
        ((e.continuousOn.continuousAt (by rw [heS]; exact univ_mem)).comp hinv).snd
      apply hc.congr_of_eventuallyEq
      filter_upwards [p.open_baseSet.mem_nhds hp] with y hy
      symm
      rw [← p.mk_symm hy, ← p.symmL_apply (R := ℝ) hy,
        ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) (he' y)]
      rfl
    have hval : L x (s x) = 1 := by
      ext v
      change e.continuousLinearMapAt ℝ x (p.symmL ℝ x
        (p.continuousLinearMapAt ℝ x (e.symmL ℝ x v))) = v
      rw [p.symmL_continuousLinearMapAt hp, e.continuousLinearMapAt_symmL (he' x)]
    have hmem : ∀ᶠ y in 𝓝 x, s y ∈ t y :=
      hcoord.eventually_mem (by rw [hval]; exact Metric.ball_mem_nhds _ zero_lt_one)
    have : MemTrivializationAtlas (Trivial.trivialization B F) :=
      (inferInstance : MemTrivializationAtlas (trivializationAt F (Trivial B F) x))
    let q := (Trivial.trivialization B F).continuousLinearMap (RingHom.id ℝ) p
    have : MemTrivializationAtlas q := by dsimp [q]; infer_instance
    have hq : q.baseSet = p.baseSet := by simp [q]
    have hs : ContMDiffOn (𝓘(ℝ, G)) ((𝓘(ℝ, G)).prod (𝓘(ℝ, F →L[ℝ] F))) ∞
        (fun y => TotalSpace.mk' (F →L[ℝ] F) y (s y)) p.baseSet := by
      rw [← hq]
      apply q.contMDiffOn_section_baseSet_iff.mpr
      apply (contMDiffOn_const (c := C)).congr
      intro y hy
      have hyp : y ∈ p.baseSet := hq ▸ hy
      change (q (TotalSpace.mk' _ y (s y))).2 = C
      rw [Trivialization.continuousLinearMap_apply]
      simp only [Trivial.symmL_trivialization, ContinuousLinearMap.comp_id]
      ext v
      change p.continuousLinearMapAt ℝ y (p.symmL ℝ y (C v)) = C v
      exact p.continuousLinearMapAt_symmL hyp _
    refine ⟨p.baseSet ∩ {y | s y ∈ t y}, inter_mem (p.open_baseSet.mem_nhds hp) hmem,
      s, hs.mono inter_subset_left, fun y hy => hy.2⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (𝓘(ℝ, G)) (fun x : B => F →L[ℝ] E x) t ht hloc
  refine ⟨s, fun x => ?_⟩
  have hu : IsUnit (L x (s x)) := by
    have hb : L x (s x) ∈ Metric.ball (1 : F →L[ℝ] F) 1 := hs x
    have hh : ‖1 - L x (s x)‖ < 1 := by
      rwa [norm_sub_rev, ← dist_eq_norm]
    have := isUnit_one_sub_of_norm_lt_one hh
    rwa [sub_sub_self] at this
  obtain ⟨u, hu⟩ := hu
  let k := (ContinuousLinearEquiv.ofUnit u).trans
    (e.continuousLinearEquivAt ℝ x (he' x)).symm
  refine ⟨k, ?_⟩
  ext v
  change (e.continuousLinearEquivAt ℝ x (he' x)).symm (u.val v) = s x v
  rw [hu]
  change (e.continuousLinearEquivAt ℝ x (he' x)).symm
    (e.continuousLinearMapAt ℝ x (s x v)) = s x v
  rw [e.symm_continuousLinearEquivAt_eq (he' x)]
  exact e.symmL_continuousLinearMapAt (he' x) _


omit [T2Space B] [SecondCountableTopology B] [FiniteDimensional ℝ G]
  [IsManifold (𝓘(ℝ, G)) ∞ B] [FiniteDimensional ℝ F] in
theorem frame_coord_smooth
    (s : Cₛ^∞⟮𝓘(ℝ, G); F →L[ℝ] F, fun x : B => F →L[ℝ] E x⟯)
    (p : Trivialization F (TotalSpace.proj (F := F) (E := E))) [MemTrivializationAtlas p]
    {x : B} (hx : x ∈ p.baseSet) :
    ContMDiffAt (𝓘(ℝ, G)) (𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y => (p.continuousLinearMapAt ℝ y).comp (s y)) x := by
  have : MemTrivializationAtlas (Trivial.trivialization B F) :=
    (inferInstance : MemTrivializationAtlas (trivializationAt F (Trivial B F) x))
  let q := (Trivial.trivialization B F).continuousLinearMap (RingHom.id ℝ) p
  have : MemTrivializationAtlas q := by dsimp [q]; infer_instance
  have hq : x ∈ q.baseSet := by simpa [q] using hx
  have hs := (q.contMDiffAt_section_iff (n := ∞) (IB := 𝓘(ℝ, G)) (s := fun y => s y) hq).mp
    (s.contMDiff x)
  apply hs.congr_of_eventuallyEq
  filter_upwards [] with y
  ext v
  change ((p.continuousLinearMapAt ℝ y).comp (s y)) v =
    (q (TotalSpace.mk' _ y (s y))).2 v
  rw [Trivialization.continuousLinearMap_apply]
  simp

omit [T2Space B] [SecondCountableTopology B] [FiniteDimensional ℝ G]
  [IsManifold (𝓘(ℝ, G)) ∞ B] in
theorem frame_trivialization
    (s : Cₛ^∞⟮𝓘(ℝ, G); F →L[ℝ] F, fun x : B => F →L[ℝ] E x⟯)
    (hs : ∀ x, (s x).IsInvertible) :
    ∃ e : Trivialization F (TotalSpace.proj (F := F) (E := E)),
      e.baseSet = univ ∧ e.IsLinear ℝ ∧
      ContMDiff ((𝓘(ℝ, G)).prod (𝓘(ℝ, F))) ((𝓘(ℝ, G)).prod (𝓘(ℝ, F))) ∞ e ∧
      ContMDiff ((𝓘(ℝ, G)).prod (𝓘(ℝ, F))) ((𝓘(ℝ, G)).prod (𝓘(ℝ, F))) ∞
        e.toOpenPartialHomeomorph.symm := by
  classical
  choose k hk using hs
  let f (z : TotalSpace F E) : B × F := (z.proj, (k z.proj).symm z.2)
  let g (z : B × F) : TotalSpace F E := ⟨z.1, k z.1 z.2⟩
  have hg : ContMDiff ((𝓘(ℝ, G)).prod (𝓘(ℝ, F))) ((𝓘(ℝ, G)).prod (𝓘(ℝ, F))) ∞ g := by
    intro z
    let p := trivializationAt F E z.1
    have hp : z.1 ∈ p.baseSet := mem_baseSet_trivializationAt _ _ _
    have hpg : g z ∈ p.source := p.mem_source.mpr hp
    refine (p.contMDiffAt_iff hpg).mpr ⟨contMDiffAt_fst, ?_⟩
    have hC := frame_coord_smooth s p hp
    have hc : ContMDiffAt ((𝓘(ℝ, G)).prod (𝓘(ℝ, F))) (𝓘(ℝ, F)) ∞
        (fun q : B × F => (p.continuousLinearMapAt ℝ q.1).comp (s q.1) q.2) z :=
      (hC.comp z contMDiffAt_fst).clm_apply contMDiffAt_snd
    apply hc.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually_mem (p.open_baseSet.mem_nhds hp)] with y hy
    change (p (TotalSpace.mk' F y.1 (k y.1 y.2))).2 =
      p.continuousLinearMapAt ℝ y.1 (s y.1 y.2)
    rw [← p.continuousLinearMapAt_apply_of_mem (R := ℝ) hy]
    rw [← hk y.1]
    rfl
  have hf : ContMDiff ((𝓘(ℝ, G)).prod (𝓘(ℝ, F))) ((𝓘(ℝ, G)).prod (𝓘(ℝ, F))) ∞ f := by
    intro z
    let p := trivializationAt F E z.proj
    have hp : z.proj ∈ p.baseSet := mem_baseSet_trivializationAt _ _ _
    have hzp : z ∈ p.source := p.mem_source.mpr hp
    let C (y : B) := (p.continuousLinearMapAt ℝ y).comp (s y)
    have hC : ContMDiffAt (𝓘(ℝ, G)) (𝓘(ℝ, F →L[ℝ] F)) ∞ C z.proj :=
      frame_coord_smooth s p hp
    have hEq (y : B) (hy : y ∈ p.baseSet) :
        C y = ((k y).trans (p.continuousLinearEquivAt ℝ y hy) : F →L[ℝ] F) := by
      ext v
      change p.continuousLinearMapAt ℝ y (s y v) =
        p.continuousLinearEquivAt ℝ y hy (k y v)
      rw [p.coe_continuousLinearEquivAt_eq hy, ← hk y]
      rfl
    have hInvAt : ContMDiffAt (𝓘(ℝ, F →L[ℝ] F)) (𝓘(ℝ, F →L[ℝ] F)) ∞
        ContinuousLinearMap.inverse (C z.proj) := by
      rw [hEq z.proj hp]
      exact (contDiffAt_map_inverse _).contMDiffAt
    have hD : ContMDiffAt (𝓘(ℝ, G)) (𝓘(ℝ, F →L[ℝ] F)) ∞
        (fun y => (C y).inverse) z.proj := hInvAt.comp _ hC
    have hproj : ContMDiffAt ((𝓘(ℝ, G)).prod (𝓘(ℝ, F))) (𝓘(ℝ, G)) ∞
        (TotalSpace.proj (F := F) (E := E)) z := contMDiffAt_proj E
    have hpAt : ContMDiffAt ((𝓘(ℝ, G)).prod (𝓘(ℝ, F))) ((𝓘(ℝ, G)).prod (𝓘(ℝ, F))) ∞ p z :=
      p.contMDiffOn.contMDiffAt (p.open_source.mem_nhds hzp)
    have hc : ContMDiffAt ((𝓘(ℝ, G)).prod (𝓘(ℝ, F))) (𝓘(ℝ, F)) ∞
        (fun w : TotalSpace F E => (C w.proj).inverse (p w).2) z :=
      (hD.comp z hproj).clm_apply hpAt.snd
    refine hproj.prodMk (hc.congr_of_eventuallyEq ?_)
    filter_upwards [p.open_source.mem_nhds hzp] with w hw
    have hw' := p.mem_source.mp hw
    change (k w.proj).symm w.2 = (C w.proj).inverse (p w).2
    rw [hEq _ hw', ContinuousLinearMap.inverse_equiv]
    change (k w.proj).symm w.2 =
      (k w.proj).symm ((p.continuousLinearEquivAt ℝ w.proj hw').symm (p w).2)
    congr 1
    rw [show (p w).2 = p.continuousLinearEquivAt ℝ w.proj hw' w.2 from rfl]
    exact ((p.continuousLinearEquivAt ℝ w.proj hw').symm_apply_apply _).symm
  let h : TotalSpace F E ≃ₜ B × F :=
    { toFun := f
      invFun := g
      left_inv := by
        rintro ⟨b, v⟩
        change TotalSpace.mk' F b (k b ((k b).symm v)) = ⟨b, v⟩
        rw [ContinuousLinearEquiv.apply_symm_apply]
      right_inv := by
        rintro ⟨b, v⟩
        change (b, (k b).symm (k b v)) = (b, v)
        rw [ContinuousLinearEquiv.symm_apply_apply]
      continuous_toFun := hf.continuous
      continuous_invFun := hg.continuous }
  let e : Trivialization F (TotalSpace.proj (F := F) (E := E)) :=
    { toOpenPartialHomeomorph := h.toOpenPartialHomeomorph
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := univ_prod_univ.symm
      proj_toFun := fun _ _ => rfl }
  refine ⟨e, rfl, ?_, hf, hg⟩
  constructor
  intro x hx
  exact ⟨fun a b => (k x).symm.map_add a b, fun c a => (k x).symm.map_smul c a⟩

end
end OMA.Aux_mo_62997

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62997.main) := by
  classical
  intro h
  apply h
  intro m r B _ _ _ _ _ E _ _ _ _ _ _ _ hE
  rcases hE with ⟨e, he, hlin⟩
  let (x : B) : AddCommGroup (E x) := Module.addCommMonoidToAddCommGroup ℝ
  have (x : B) : IsTopologicalAddGroup (E x) :=
    (VectorBundle.continuousLinearEquivAt ℝ (OMA.S_mo_62997.Coordinates r) E x).toContinuousAddEquiv.isTopologicalAddGroup
  have (x : B) : ContinuousSMul ℝ (E x) :=
    (VectorBundle.continuousLinearEquivAt ℝ (OMA.S_mo_62997.Coordinates r) E x).continuousSMul
  obtain ⟨s, hs⟩ := OMA.Aux_mo_62997.exists_frame (G := OMA.S_mo_62997.Coordinates m) e he
  exact OMA.Aux_mo_62997.frame_trivialization s hs
