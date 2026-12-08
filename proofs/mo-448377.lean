import OMAStatements.S_mo_448377
import Mathlib

namespace OMA.P_mo_448377

open OMA.S_mo_448377 MeasureTheory Metric Set Real Filter
open scoped ContDiff Manifold Topology ENNReal

/-! ### Section 1: Local regular zero-sets in `ℝ⁴` are embedded closed smooth `3`-manifolds -/

/-- A subset `M ⊆ ℝ⁴` is a local regular zero-set if every `p ∈ M` has an open neighbourhood on
which `M` is cut out by a `C^∞` real-valued function with nonvanishing derivative at `p`. -/
def IsLocalRegularZeroSet (M : Set (Euclidean 4)) : Prop :=
  ∀ p ∈ M, ∃ (U : Set (Euclidean 4)) (g : Euclidean 4 → ℝ),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      (∀ x ∈ U, x ∈ M ↔ g x = 0) ∧ fderiv ℝ g p ≠ 0

lemma isLocalRegularZeroSet_union {A B : Set (Euclidean 4)}
    (hA : IsClosed A) (hB : IsClosed B) (hdisj : Disjoint A B)
    (hrA : IsLocalRegularZeroSet A) (hrB : IsLocalRegularZeroSet B) :
    IsLocalRegularZeroSet (A ∪ B) := by
  intro p hp
  rcases hp with hpA | hpB
  · obtain ⟨U, g, hUo, hpU, hgs, hiff, hfd⟩ := hrA p hpA
    have hpB' : p ∈ Bᶜ := Disjoint.notMem_of_mem_left hdisj hpA
    refine ⟨U ∩ Bᶜ, g, hUo.inter hB.isOpen_compl, ⟨hpU, hpB'⟩,
      hgs.mono inter_subset_left, ?_, hfd⟩
    intro x ⟨hxU, hxB⟩
    exact ⟨fun h => (hiff x hxU).1 (h.resolve_right hxB), fun h => Or.inl ((hiff x hxU).2 h)⟩
  · obtain ⟨U, g, hUo, hpU, hgs, hiff, hfd⟩ := hrB p hpB
    have hpA' : p ∈ Aᶜ := Disjoint.notMem_of_mem_right hdisj hpB
    refine ⟨U ∩ Aᶜ, g, hUo.inter hA.isOpen_compl, ⟨hpU, hpA'⟩,
      hgs.mono inter_subset_left, ?_, hfd⟩
    intro x ⟨hxU, hxA⟩
    exact ⟨fun h => (hiff x hxU).1 (h.resolve_left hxA), fun h => Or.inr ((hiff x hxU).2 h)⟩

lemma isLocalRegularZeroSet_translate {M : Set (Euclidean 4)} (v : Euclidean 4)
    (hM : IsLocalRegularZeroSet M) :
    IsLocalRegularZeroSet ((fun x => x + v) '' M) := by
  intro p hp
  rcases hp with ⟨q, hqM, rfl⟩
  obtain ⟨U, g, hUo, hqU, hgs, hiff, hfd⟩ := hM q hqM
  refine ⟨(fun x => x - v) ⁻¹' U, fun x => g (x - v),
    hUo.preimage (continuous_id.sub continuous_const), by simpa using hqU,
    hgs.comp (contDiff_id.sub contDiff_const).contDiffOn (fun _ hx => hx), ?_, ?_⟩
  · intro x hx
    simp only [mem_image, mem_preimage] at hx ⊢
    constructor
    · rintro ⟨y, hyM, rfl⟩
      rw [add_sub_cancel_right] at hx ⊢
      exact (hiff y hx).1 hyM
    · intro hgx
      exact ⟨x - v, (hiff (x - v) hx).2 hgx, sub_add_cancel x v⟩
  · have hsub : HasFDerivAt (fun x : Euclidean 4 => x - v)
        (ContinuousLinearMap.id ℝ (Euclidean 4)) (q + v) :=
      (hasFDerivAt_id (q + v)).sub_const v
    intro h0
    apply hfd
    by_cases hdiff : DifferentiableAt ℝ g q
    · have hc : HasFDerivAt (fun x : Euclidean 4 => g (x - v)) (fderiv ℝ g q) (q + v) := by
        have h1 : HasFDerivAt g (fderiv ℝ g q) (q + v - v) := by
          simpa [add_sub_cancel_right] using hdiff.hasFDerivAt
        exact (h1.comp (q + v) hsub).congr_fderiv (ContinuousLinearMap.comp_id _)
      rw [hc.fderiv] at h0
      exact h0
    · exact fderiv_zero_of_not_differentiableAt hdiff

/-- Continuous linear equivalence `(ℝ³ × ℝ) ≃L[ℝ] ℝ⁴`. -/
noncomputable def equiv31 : (Euclidean 3 × ℝ) ≃L[ℝ] Euclidean 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.equiv 2 (Fin 4 → ℝ) |>.symm
        (Fin.snoc (WithLp.equiv 2 (Fin 3 → ℝ) p.1) p.2)
      invFun := fun x =>
        (WithLp.equiv 2 (Fin 3 → ℝ) |>.symm (fun j : Fin 3 => x j.castSucc), x 3)
      map_add' := fun p q => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc]
      map_smul' := fun c p => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc]
      left_inv := fun p => by
        ext j <;> simp [Fin.snoc]
      right_inv := fun x => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc] }

@[simp] lemma equiv31_apply_castSucc (p : Euclidean 3 × ℝ) (j : Fin 3) :
    equiv31 p j.castSucc = p.1 j := by
  simp [equiv31, Fin.snoc]

@[simp] lemma equiv31_apply_last (p : Euclidean 3 × ℝ) :
    equiv31 p 3 = p.2 := by
  change equiv31 p (Fin.last 3) = p.2
  simp [equiv31, Fin.snoc]

@[simp] lemma equiv31_symm_fst (x : Euclidean 4) (j : Fin 3) :
    (equiv31.symm x).1 j = x j.castSucc := rfl

@[simp] lemma equiv31_symm_snd (x : Euclidean 4) :
    (equiv31.symm x).2 = x 3 := rfl

/-- Local slice-chart data around a point of `M ⊆ ℝ⁴`. -/
structure SliceChart (M : Set (Euclidean 4)) (p : Euclidean 4) where
  e : OpenPartialHomeomorph (Euclidean 4) (Euclidean 4)
  mem_source : p ∈ e.source
  smooth_to : ContDiffOn ℝ ∞ e e.source
  smooth_inv : ContDiffOn ℝ ∞ e.symm e.target
  mem_iff : ∀ x ∈ e.source, x ∈ M ↔ e x 3 = 0

lemma exists_sliceChart_of_localRegularZeroSet {M : Set (Euclidean 4)}
    (hreg : IsLocalRegularZeroSet M) {p : Euclidean 4} (hp : p ∈ M) :
    Nonempty (SliceChart M p) := by
  obtain ⟨U, g, hUo, hpU, hgs, hiff, hfd⟩ := hreg p hp
  set L : Euclidean 4 →L[ℝ] ℝ := fderiv ℝ g p
  have hex : ∃ i₀ : Fin 4, L (EuclideanSpace.single i₀ 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hfd
    ext x
    have hx : x = ∑ i : Fin 4, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hx, map_sum]
    simp [hall]
  obtain ⟨i₀, hi₀⟩ := hex
  set c : ℝ := L (EuclideanSpace.single i₀ 1)
  set proj : Euclidean 4 →L[ℝ] Euclidean 3 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => x (i₀.succAbove j))
        map_add' := fun x y => by ext j; simp
        map_smul' := fun r x => by ext j; simp }
  set Φ : Euclidean 4 → Euclidean 4 := fun x => equiv31 (proj x, g x)
  set A : Euclidean 4 →L[ℝ] Euclidean 4 :=
    equiv31.toContinuousLinearMap.comp (proj.prod L)
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ U :=
    equiv31.contDiff.comp_contDiffOn (proj.contDiff.contDiffOn.prodMk hgs)
  have hg_at : ContDiffAt ℝ ∞ g p := hgs.contDiffAt (hUo.mem_nhds hpU)
  have hg_strict : HasStrictFDerivAt g L p :=
    hg_at.hasStrictFDerivAt (by simp)
  have hΦ_strict : HasStrictFDerivAt Φ A p :=
    equiv31.toContinuousLinearMap.hasStrictFDerivAt.comp p
      (proj.hasStrictFDerivAt.prodMk hg_strict)
  -- Build explicit inverse of `A`
  let lift3 : Euclidean 3 →ₗ[ℝ] Euclidean 4 :=
    { toFun := fun u => ∑ j : Fin 3, u j • EuclideanSpace.single (i₀.succAbove j) (1 : ℝ)
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [mul_smul, Finset.smul_sum] }
  let B_lin : Euclidean 4 →ₗ[ℝ] Euclidean 4 :=
    { toFun := fun y =>
        let q := equiv31.symm y
        let w := lift3 q.1
        w + (c⁻¹ * (q.2 - L w)) • EuclideanSpace.single i₀ (1 : ℝ)
      map_add' := fun y₁ y₂ => by
        simp only [map_add, Prod.fst_add, Prod.snd_add]
        have hcoef : c⁻¹ * ((equiv31.symm y₁).2 + (equiv31.symm y₂).2 -
            (L (lift3 (equiv31.symm y₁).1) + L (lift3 (equiv31.symm y₂).1))) =
          c⁻¹ * ((equiv31.symm y₁).2 - L (lift3 (equiv31.symm y₁).1)) +
            c⁻¹ * ((equiv31.symm y₂).2 - L (lift3 (equiv31.symm y₂).1)) := by ring
        rw [hcoef, add_smul]; abel
      map_smul' := fun r y => by
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        have hcoef : c⁻¹ * (r * (equiv31.symm y).2 - r * L (lift3 (equiv31.symm y).1)) =
          r * (c⁻¹ * ((equiv31.symm y).2 - L (lift3 (equiv31.symm y).1))) := by ring
        rw [hcoef, mul_smul, smul_add] }
  have hproj_lift : ∀ u : Euclidean 3, proj (lift3 u) = u := by
    intro u; ext j
    simp [proj, lift3, Fin.succAbove_right_injective.eq_iff]
  have hproj_single : proj (EuclideanSpace.single i₀ (1 : ℝ)) = 0 := by
    ext j; simp [proj]
  have hAB : ∀ y, A (B_lin y) = y := by
    intro y
    apply equiv31.symm.injective
    ext j
    · simp [A, B_lin, map_add, map_smul, hproj_lift, hproj_single]
    · simp only [A, B_lin, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.prod_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul]
      change L (lift3 (equiv31.symm y).1) +
        c⁻¹ * ((equiv31.symm y).2 - L (lift3 (equiv31.symm y).1)) * c = (equiv31.symm y).2
      field_simp [hi₀]
      ring
  have hBA : ∀ x, B_lin (A x) = x := by
    intro x
    have hsplit : x = lift3 (proj x) + x i₀ • EuclideanSpace.single i₀ (1 : ℝ) := by
      ext k
      rcases eq_or_ne k i₀ with rfl | hk
      · simp [lift3, (Fin.succAbove_ne k _).symm]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        simp [proj, lift3, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
    have hLx : L x = L (lift3 (proj x)) + x i₀ * c := by
      conv_lhs => rw [hsplit]
      simp [map_add, map_smul, c]
    change lift3 (proj x) + (c⁻¹ * (L x - L (lift3 (proj x)))) • EuclideanSpace.single i₀ (1 : ℝ) = x
    have hcoeff : c⁻¹ * (L x - L (lift3 (proj x))) = x i₀ := by
      rw [hLx]; field_simp [hi₀]; ring
    rw [hcoeff]
    exact hsplit.symm
  let Aequiv : Euclidean 4 ≃L[ℝ] Euclidean 4 :=
    LinearEquiv.toContinuousLinearEquiv
      { toLinearMap := A.toLinearMap
        invFun := B_lin
        left_inv := hBA
        right_inv := hAB }
  have hΦ_strict' : HasStrictFDerivAt Φ (Aequiv : Euclidean 4 →L[ℝ] Euclidean 4) p := hΦ_strict
  let e0 := hΦ_strict'.toOpenPartialHomeomorph Φ
  have hpe0 : p ∈ e0.source := hΦ_strict'.mem_toOpenPartialHomeomorph_source
  -- Shrink source so `source ⊆ U` and `LinearMap.det (fderiv Φ x) ≠ 0` on all of `source`
  let invSet : Set (Euclidean 4) :=
    {x | x ∈ U ∧ ∃ E : Euclidean 4 ≃L[ℝ] Euclidean 4, (E : Euclidean 4 →L[ℝ] Euclidean 4) =
      fderiv ℝ Φ x}
  have hinv_nhds : invSet ∈ 𝓝 p := by
    have hcont : ContinuousAt (fderiv ℝ Φ) p :=
      (hΦ_smooth.contDiffAt (hUo.mem_nhds hpU)).continuousAt_fderiv (by simp)
    have hdet_cont : Continuous (fun T : Euclidean 4 →L[ℝ] Euclidean 4 =>
        LinearMap.det T.toLinearMap) := ContinuousLinearMap.continuous_det
    have hopen : IsOpen {T : Euclidean 4 →L[ℝ] Euclidean 4 | LinearMap.det T.toLinearMap ≠ 0} :=
      isOpen_ne.preimage hdet_cont
    have hp_mem : fderiv ℝ Φ p ∈
        {T : Euclidean 4 →L[ℝ] Euclidean 4 | LinearMap.det T.toLinearMap ≠ 0} := by
      change LinearMap.det (fderiv ℝ Φ p).toLinearMap ≠ 0
      rw [hΦ_strict'.hasFDerivAt.fderiv]
      intro h0
      have hmul : LinearMap.det (Aequiv.toLinearMap.comp Aequiv.symm.toLinearMap) = 1 := by
        rw [show Aequiv.toLinearMap.comp Aequiv.symm.toLinearMap = LinearMap.id by ext v; simp,
          LinearMap.det_id]
      rw [LinearMap.det_comp] at hmul
      change LinearMap.det Aequiv.toLinearMap = 0 at h0
      rw [h0, zero_mul] at hmul
      exact zero_ne_one hmul
    filter_upwards [hUo.mem_nhds hpU, hcont.preimage_mem_nhds (hopen.mem_nhds hp_mem)]
      with x hxU hdetx
    let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    have hm_det : (LinearMap.toMatrix b4 b4 (fderiv ℝ Φ x).toLinearMap).det ≠ 0 := by
      rwa [LinearMap.det_toMatrix]
    have hinj : Function.Injective (fderiv ℝ Φ x).toLinearMap :=
      LinearMap.ker_eq_bot.1 (by
        rw [Submodule.eq_bot_iff]
        intro v hv
        have hmv : (LinearMap.toMatrix b4 b4 (fderiv ℝ Φ x).toLinearMap).mulVec (b4.repr v) = 0 := by
          rw [LinearMap.toMatrix_mulVec_repr, LinearMap.mem_ker.1 hv, map_zero]; rfl
        exact b4.repr.injective (by
          simpa using Matrix.eq_zero_of_mulVec_eq_zero hm_det hmv))
    have hbij : Function.Bijective (fderiv ℝ Φ x).toLinearMap :=
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    exact ⟨hxU, (LinearEquiv.ofBijective (fderiv ℝ Φ x).toLinearMap hbij).toContinuousLinearEquiv,
      by ext v; rfl⟩
  obtain ⟨W, hWsub, hWo, hpW⟩ := _root_.mem_nhds_iff.1 hinv_nhds
  let e := e0.restrOpen W hWo
  have hpe : p ∈ e.source := ⟨hpe0, hpW⟩
  have heU : e.source ⊆ U := fun x hx => (hWsub hx.2).1
  have hto : ContDiffOn ℝ ∞ e e.source := hΦ_smooth.mono heU
  have hinv : ContDiffOn ℝ ∞ e.symm e.target := by
    intro y hy
    refine ContDiffAt.contDiffWithinAt ?_
    have hxs : e.symm y ∈ e.source := e.map_target hy
    obtain ⟨hxU, E, hE⟩ := hWsub hxs.2
    have hΦx : ContDiffAt ℝ ∞ Φ (e.symm y) := hΦ_smooth.contDiffAt (hUo.mem_nhds hxU)
    have hfΦ : HasFDerivAt Φ (E : Euclidean 4 →L[ℝ] Euclidean 4) (e.symm y) := by
      rw [hE]; exact (hΦx.differentiableAt (by simp)).hasFDerivAt
    have hy0 : y ∈ e0.target := by
      have : e (e.symm y) = y := e.right_inv hy
      rw [← this]; exact e0.map_source hxs.1
    exact e0.contDiffAt_symm hy0 hfΦ hΦx
  refine ⟨⟨e, hpe, hto, hinv, ?_⟩⟩
  intro x hx
  have hxeq : e x 3 = g x := by
    change Φ x 3 = g x
    simp [Φ]
  rw [hxeq]
  exact hiff x (heU hx)

noncomputable def SliceChart.domChart {M : Set (Euclidean 4)} {p : Euclidean 4} (hp : p ∈ M)
    (sc : SliceChart M p) : OpenPartialHomeomorph ↥M (Euclidean 3) where
  toFun q := (equiv31.symm (sc.e q.1)).1
  invFun u := by
    classical
    exact if h : equiv31 (u, 0) ∈ sc.e.target then
      ⟨sc.e.symm (equiv31 (u, 0)),
        (sc.mem_iff _ (sc.e.map_target h)).2 (by rw [sc.e.right_inv h, equiv31_apply_last])⟩
    else ⟨p, hp⟩
  source := Subtype.val ⁻¹' sc.e.source
  target := (fun u : Euclidean 3 => equiv31 (u, 0)) ⁻¹' sc.e.target
  map_source' := by
    intro q hq
    simp only [mem_preimage] at hq ⊢
    have h3 : sc.e q.1 3 = 0 := (sc.mem_iff q.1 hq).1 q.2
    have heq : equiv31 ((equiv31.symm (sc.e q.1)).1, 0) = sc.e q.1 := by
      apply equiv31.symm.injective
      ext j <;> simp [h3]
    rw [heq]
    exact sc.e.map_source hq
  map_target' := by
    intro u hu
    simp only [mem_preimage] at hu ⊢
    rw [dif_pos hu]
    exact sc.e.map_target hu
  left_inv' := by
    intro q hq
    simp only [mem_preimage] at hq
    have h3 : sc.e q.1 3 = 0 := (sc.mem_iff q.1 hq).1 q.2
    have heq : equiv31 ((equiv31.symm (sc.e q.1)).1, 0) = sc.e q.1 := by
      apply equiv31.symm.injective
      ext j <;> simp [h3]
    have ht : equiv31 ((equiv31.symm (sc.e q.1)).1, 0) ∈ sc.e.target := by
      rw [heq]; exact sc.e.map_source hq
    rw [dif_pos ht]
    ext
    simp [heq, sc.e.left_inv hq]
  right_inv' := by
    intro u hu
    simp only [mem_preimage] at hu
    rw [dif_pos hu, sc.e.right_inv hu, ContinuousLinearEquiv.symm_apply_apply]
  open_source := sc.e.open_source.preimage continuous_subtype_val
  open_target := sc.e.open_target.preimage
    (equiv31.continuous.comp (continuous_id.prodMk continuous_const))
  continuousOn_toFun := by
    have h1 : ContinuousOn (fun q : ↥M => sc.e q.1) (Subtype.val ⁻¹' sc.e.source) :=
      sc.e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)
    exact (continuous_fst.comp equiv31.symm.continuous).comp_continuousOn h1
  continuousOn_invFun := by
    have h1 : ContinuousOn (fun u : Euclidean 3 => sc.e.symm (equiv31 (u, 0)))
        ((fun u : Euclidean 3 => equiv31 (u, 0)) ⁻¹' sc.e.target) :=
      sc.e.continuousOn_invFun.comp
        (equiv31.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun _ h => h)
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    have h2 : Continuous (fun u : ↥((fun u : Euclidean 3 => equiv31 (u, 0)) ⁻¹' sc.e.target) =>
        sc.e.symm (equiv31 (u.1, 0))) := continuousOn_iff_continuous_domRestrict.1 h1
    refine h2.congr (fun u => ?_)
    classical
    have hu : equiv31 (u.1, 0) ∈ sc.e.target := u.2
    show sc.e.symm (equiv31 (u.1, 0)) = (if h : equiv31 (u.1, 0) ∈ sc.e.target then
      (⟨sc.e.symm (equiv31 (u.1, 0)),
        (sc.mem_iff _ (sc.e.map_target h)).2 (by rw [sc.e.right_inv h, equiv31_apply_last])⟩ : ↥M)
      else ⟨p, hp⟩).1
    rw [dif_pos hu]

lemma SliceChart.domChart_symm_val {M : Set (Euclidean 4)} {p : Euclidean 4} (hp : p ∈ M)
    (sc : SliceChart M p) {u : Euclidean 3} (hu : equiv31 (u, 0) ∈ sc.e.target) :
    ((sc.domChart hp).symm u).1 = sc.e.symm (equiv31 (u, 0)) := by
  classical
  show (if h : equiv31 (u, 0) ∈ sc.e.target then
    (⟨sc.e.symm (equiv31 (u, 0)),
      (sc.mem_iff _ (sc.e.map_target h)).2 (by rw [sc.e.right_inv h, equiv31_apply_last])⟩ : ↥M)
    else ⟨p, hp⟩).1 = sc.e.symm (equiv31 (u, 0))
  rw [dif_pos hu]

lemma isEmbeddedClosedManifold_of_localRegularZeroSet {M : Set (Euclidean 4)}
    (hcomp : IsCompact M) (hne : M.Nonempty) (hreg : IsLocalRegularZeroSet M) :
    IsEmbeddedClosedManifold 3 M := by
  classical
  have sc : ∀ q : ↥M, SliceChart M q.1 :=
    fun q => Classical.choice (exists_sliceChart_of_localRegularZeroSet hreg q.2)
  let dc : ↥M → OpenPartialHomeomorph ↥M (Euclidean 3) := fun q => (sc q).domChart q.2
  let cs : ChartedSpace (Euclidean 3) ↥M :=
    { atlas := Set.range dc
      chartAt := dc
      mem_chart_source := fun q => (sc q).mem_source
      chart_mem_atlas := fun q => ⟨q, rfl⟩ }
  let _ : ChartedSpace (Euclidean 3) ↥M := cs
  have hgp : HasGroupoid ↥M (contDiffGroupoid ∞ (𝓡 3)) := by
    apply hasGroupoid_of_pregroupoid
    rintro _ _ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩
    show ContDiffOn ℝ ∞ ((𝓡 3) ∘ (dc q₂ ∘ (dc q₁).symm) ∘ (𝓡 3).symm)
      ((𝓡 3).symm ⁻¹' ((dc q₁).symm ≫ₕ dc q₂).source ∩ range (𝓡 3))
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id_eq, range_id, inter_univ]
    set S := ((dc q₁).symm ≫ₕ dc q₂).source
    let emb : Euclidean 3 → Euclidean 4 := fun u => equiv31 (u, 0)
    have hemb : ContDiff ℝ ∞ emb :=
      equiv31.contDiff.comp (contDiff_id.prodMk contDiff_const)
    have hinv1 : ContDiffOn ℝ ∞ (fun u => (sc q₁).e.symm (emb u)) S :=
      (sc q₁).smooth_inv.comp hemb.contDiffOn (fun u hu => hu.1)
    have hmaps : MapsTo (fun u => (sc q₁).e.symm (emb u)) S (sc q₂).e.source := by
      intro u hu
      have hu2 : equiv31 (u, 0) ∈ (sc q₁).e.target := hu.1
      have hsym : ((dc q₁).symm u).1 = (sc q₁).e.symm (emb u) := (sc q₁).domChart_symm_val q₁.2 hu2
      have hm : (dc q₁).symm u ∈ (dc q₂).source := hu.2
      change ((dc q₁).symm u).1 ∈ (sc q₂).e.source at hm
      rwa [hsym] at hm
    have hcomp12 : ContDiffOn ℝ ∞ (fun u => (sc q₂).e ((sc q₁).e.symm (emb u))) S :=
      (sc q₂).smooth_to.comp hinv1 hmaps
    have hproj : ContDiff ℝ ∞ (fun y : Euclidean 4 => (equiv31.symm y).1) :=
      contDiff_fst.comp equiv31.symm.contDiff
    refine (hproj.comp_contDiffOn hcomp12).congr (fun u hu => ?_)
    have hu2 : equiv31 (u, 0) ∈ (sc q₁).e.target := hu.1
    show (equiv31.symm ((sc q₂).e ((sc q₁).domChart q₁.2 |>.symm u).1)).1 =
      (equiv31.symm ((sc q₂).e ((sc q₁).e.symm (emb u)))).1
    rw [(sc q₁).domChart_symm_val q₁.2 hu2]
  have hman : IsManifold (𝓡 3) ∞ ↥M := ⟨⟩
  have _ : CompactSpace ↥M := isCompact_iff_compactSpace.1 hcomp
  have _ : Nonempty ↥M := hne.to_subtype
  refine ⟨↥M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    cs, hman, Subtype.val, ?_, Subtype.range_coe⟩
  refine ⟨⟨ℝ, inferInstance, inferInstance, fun q => ?_⟩, Topology.IsEmbedding.subtypeVal⟩
  have hdom_max : dc q ∈ IsManifold.maximalAtlas (𝓡 3) ∞ ↥M :=
    IsManifold.subset_maximalAtlas ⟨q, rfl⟩
  have hcod_max : (sc q).e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Euclidean 4) := by
    rw [IsManifold.mem_maximalAtlas_iff]
    intro e' he'
    have he'_eq : e' = OpenPartialHomeomorph.refl (Euclidean 4) := by
      simpa using he'
    subst he'_eq
    constructor
    · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      exact ⟨by simpa [contDiffPregroupoid] using (sc q).smooth_inv,
             by simpa [contDiffPregroupoid] using (sc q).smooth_to⟩
    · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      exact ⟨by simpa [contDiffPregroupoid] using (sc q).smooth_to,
             by simpa [contDiffPregroupoid] using (sc q).smooth_inv⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts equiv31 (dc q) (sc q).e
    (sc q).mem_source (sc q).mem_source hdom_max hcod_max (fun _ h => h) ?_
  intro u hu
  have hu' : equiv31 (u, 0) ∈ (sc q).e.target := hu.2
  change (sc q).e (((dc q).symm u).1) = equiv31 (u, 0)
  have hsym : ((dc q).symm u).1 = (sc q).e.symm (equiv31 (u, 0)) := (sc q).domChart_symm_val q.2 hu'
  rw [hsym, (sc q).e.right_inv hu']

/-! ### Section 2: Measure-preserving coordinate splits and polar integrals -/

noncomputable def fin4To22 : (Fin 4 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) where
  toFun f := ((f 0, f 1), (f 2, f 3))
  invFun p i :=
    if i = 0 then p.1.1 else if i = 1 then p.1.2 else if i = 2 then p.2.1 else p.2.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  measurable_toFun :=
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
      ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3))
  measurable_invFun := measurable_pi_lambda _ fun i => by
    fin_cases i
    · exact measurable_fst.comp measurable_fst
    · exact measurable_snd.comp measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd

noncomputable def euc4To22 : Euclidean 4 ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans fin4To22

lemma measurePreserving_euc4To22 : MeasurePreserving euc4To22 volume volume := by
  have mp0 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have mp1 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have mp2 := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have mp_step : MeasurePreserving (fun f : Fin 4 → ℝ => (f 0, (f 1, (f 2, f 3)))) volume volume :=
    ((MeasurePreserving.id volume).prod ((MeasurePreserving.id volume).prod mp2 |>.comp mp1)).comp mp0
  have mp_assoc : MeasurePreserving
      (fun q : ℝ × (ℝ × (ℝ × ℝ)) => ((q.1, q.2.1), q.2.2)) volume volume :=
    MeasureTheory.volume_preserving_prodAssoc.symm
  have mp12 : MeasurePreserving fin4To22 volume volume := mp_assoc.comp mp_step
  exact mp12.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4))

noncomputable def shuffle121 : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × ℝ) × ℝ :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodAssoc.symm)

noncomputable def euc4To121 : Euclidean 4 ≃ᵐ ℝ × (ℝ × ℝ) × ℝ :=
  euc4To22.trans shuffle121

lemma measurePreserving_euc4To121 : MeasurePreserving euc4To121 volume volume := by
  have mpa : MeasurePreserving shuffle121 volume volume :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      MeasureTheory.volume_preserving_prodAssoc.symm).comp
      MeasureTheory.volume_preserving_prodAssoc
  exact mpa.comp measurePreserving_euc4To22

lemma lintegral_radial_r2 (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ q : ℝ × ℝ, f (√(q.1 ^ 2 + q.2 ^ 2)) =
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (2 * π * ρ) * f ρ := by
  rw [← lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • f (√((p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2))) := by
    simp only [smul_eq_mul]
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp ?_)
    exact Real.continuous_sqrt.measurable.comp
      (((measurable_fst.mul (continuous_cos.measurable.comp measurable_snd)).pow_const 2).add
        ((measurable_fst.mul (continuous_sin.measurable.comp measurable_snd)).pow_const 2))
  change ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 • f (√((p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2)) = _
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, lintegral_prod _ hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => ?_)
  have hρ0 : 0 < ρ := hρ
  have hsimp : ∀ θ ∈ Ioo (-π) π,
      ENNReal.ofReal ρ • f (√((ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2)) =
        ENNReal.ofReal ρ * f ρ := by
    intro θ _
    have hsq : (ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 = ρ ^ 2 := by
      calc (ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2
          = ρ ^ 2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
        _ = ρ ^ 2 := by rw [cos_sq_add_sin_sq, mul_one]
    rw [hsq, sqrt_sq hρ0.le, smul_eq_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioo hsimp, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
    show π - -π = 2 * π by ring, mul_right_comm,
    ← ENNReal.ofReal_mul hρ0.le, show ρ * (2 * π) = 2 * π * ρ by ring]

lemma volume_annulus_r2 (c a : ℝ) :
    volume {q : ℝ × ℝ | c < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < a} =
      ENNReal.ofReal (π * (max 0 a - max 0 c)) := by
  let S : Set (ℝ × ℝ) := {q | c < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < a}
  have hS : MeasurableSet S :=
    ((isOpen_lt continuous_const (by fun_prop : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2)).inter
      (isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) continuous_const)).measurableSet
  let T : Set ℝ := {ρ | c < ρ ^ 2 ∧ ρ ^ 2 < a}
  have hT : MeasurableSet T :=
    ((isOpen_lt continuous_const (by fun_prop : Continuous fun ρ : ℝ => ρ ^ 2)).inter
      (isOpen_lt (by fun_prop : Continuous fun ρ : ℝ => ρ ^ 2) continuous_const)).measurableSet
  rw [← lintegral_indicator_one hS]
  have hcongr : (fun q : ℝ × ℝ => S.indicator (1 : (ℝ × ℝ) → ℝ≥0∞) q) =
      (fun q : ℝ × ℝ => T.indicator (1 : ℝ → ℝ≥0∞) (√(q.1 ^ 2 + q.2 ^ 2))) := by
    ext q
    have hnn : 0 ≤ q.1 ^ 2 + q.2 ^ 2 := by positivity
    simp [S, T, Set.indicator, sq_sqrt hnn]
  rw [hcongr, lintegral_radial_r2 (T.indicator (1 : ℝ → ℝ≥0∞)) (measurable_one.indicator hT)]
  rcases le_or_gt a 0 with ha0 | ha0
  · have hempty : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal (2 * π * ρ) * T.indicator 1 ρ = 0 := by
      intro ρ hρ
      have hnot : ρ ∉ T := fun h => not_lt.2 ha0 (lt_of_le_of_lt (sq_nonneg ρ) h.2)
      simp [hnot]
    rw [setLIntegral_congr_fun measurableSet_Ioi hempty, lintegral_zero, max_eq_left ha0]
    have hle : π * (0 - max 0 c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos pi_pos.le (sub_nonpos.2 (le_max_left 0 c))
    rw [ENNReal.ofReal_eq_zero.2 hle]
  · rcases le_or_gt a c with hac | hca
    · have hempty : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal (2 * π * ρ) * T.indicator 1 ρ = 0 := by
        intro ρ _
        have hnot : ρ ∉ T := fun h => not_lt.2 hac (lt_trans h.1 h.2)
        simp [hnot]
      rw [setLIntegral_congr_fun measurableSet_Ioi hempty, lintegral_zero]
      have hle : π * (max 0 a - max 0 c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos pi_pos.le (sub_nonpos.2 (max_le_max_left 0 hac))
      rw [ENNReal.ofReal_eq_zero.2 hle]
    · set c0 := max 0 c
      have hc0 : 0 ≤ c0 := le_max_left 0 c
      have hca0 : c0 < a := max_lt ha0 hca
      have hTeq : ∀ ρ ∈ Ioi (0 : ℝ), (ρ ∈ T ↔ ρ ∈ Ioo (√c0) (√a)) := by
        intro ρ hρ
        have hρ0 : 0 < ρ := hρ
        simp only [T, mem_ofPred_eq, mem_Ioo]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨(sqrt_lt' hρ0).2 (max_lt (sq_pos_of_pos hρ0) h1), lt_sqrt_of_sq_lt h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨lt_of_le_of_lt (le_max_right 0 c) ((sqrt_lt' hρ0).1 h1), ?_⟩
          calc ρ ^ 2 < (√a) ^ 2 := sq_lt_sq' (by linarith [sqrt_nonneg a]) h2
            _ = a := sq_sqrt ha0.le
      have hfn : ∀ ρ ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (2 * π * ρ) * T.indicator 1 ρ =
            (Ioo (√c0) (√a)).indicator (fun r => ENNReal.ofReal (2 * π * r)) ρ := by
        intro ρ hρ
        by_cases hm : ρ ∈ Ioo (√c0) (√a)
        · have hmT : ρ ∈ T := (hTeq ρ hρ).2 hm
          simp [hm, hmT]
        · have hmT : ρ ∉ T := fun h => hm ((hTeq ρ hρ).1 h)
          simp [hm, hmT]
      have hsub_oo : Ioo (√c0) (√a) ⊆ Ioi (0 : ℝ) :=
        fun ρ hρ => lt_of_le_of_lt (sqrt_nonneg c0) hρ.1
      rw [setLIntegral_congr_fun measurableSet_Ioi hfn,
        lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left hsub_oo]
      have hint : IntegrableOn (fun r : ℝ => 2 * π * r) (Icc (√c0) (√a)) :=
        (continuous_const.mul continuous_id).integrableOn_Icc
      have hftc : ∫ r in (√c0)..(√a), 2 * π * r = π * (√a) ^ 2 - π * (√c0) ^ 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun r => π * r ^ 2)
          (fun r _ => by simpa [mul_comm, mul_left_comm, mul_assoc] using
            ((hasDerivAt_pow 2 r).const_mul π))
          ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo (fun r hr => by
          change 0 ≤ 2 * π * r
          have : 0 ≤ r := le_trans (sqrt_nonneg c0) hr.1.le; positivity))]
      rw [intervalIntegral.integral_of_le (sqrt_le_sqrt hca0.le),
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
      rw [hftc, sq_sqrt ha0.le, sq_sqrt hc0, max_eq_right ha0.le]
      ring_nf

/-! ### Section 3: Piece 3 — Outer-closing tube `M₃(R₃)` -/

def M3 (R3 : ℝ) : Set (Euclidean 4) :=
  {x | (√(x 0 ^ 2 + x 1 ^ 2) - R3) ^ 2 + x 2 ^ 2 + x 3 ^ 2 = (R3 - 1) ^ 2}

noncomputable def M3Param (R3 : ℝ) (θ : ℝ) (w : Euclidean 3) : Euclidean 4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
    match i with
    | 0 => (R3 + (R3 - 1) * w 0) * cos θ
    | 1 => (R3 + (R3 - 1) * w 0) * sin θ
    | 2 => (R3 - 1) * w 1
    | 3 => (R3 - 1) * w 2

lemma M3_eq_image (R3 : ℝ) (hR3 : 2 < R3) :
    M3 R3 = (fun p : ℝ × Euclidean 3 => M3Param R3 p.1 p.2) ''
      (Icc (-π) π ×ˢ Metric.sphere (0 : Euclidean 3) 1) := by
  have hb : 0 < R3 - 1 := by linarith
  ext x
  constructor
  · intro hx
    simp only [M3, mem_ofPred_eq] at hx
    set ρ := √(x 0 ^ 2 + x 1 ^ 2)
    have hle : (ρ - R3) ^ 2 ≤ (R3 - 1) ^ 2 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    have hρ_ge : 1 ≤ ρ := by
      have := abs_le.1 (sq_le_sq.1 hle)
      rw [abs_of_pos hb] at this; linarith
    set θ := Complex.arg ⟨x 0, x 1⟩
    have hθ : θ ∈ Icc (-π) π := ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have hnorm : ‖(⟨x 0, x 1⟩ : ℂ)‖ = ρ := by
      simp [ρ, Complex.norm_def, Complex.normSq_apply, sq]
    have hcos : ρ * cos θ = x 0 := by rw [← hnorm, Complex.norm_mul_cos_arg]
    have hsin : ρ * sin θ = x 1 := by rw [← hnorm, Complex.norm_mul_sin_arg]
    let w : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j =>
      match j with
      | 0 => (ρ - R3) / (R3 - 1)
      | 1 => x 2 / (R3 - 1)
      | 2 => x 3 / (R3 - 1)
    have hw : w ∈ Metric.sphere (0 : Euclidean 3) 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin 3, ‖w j‖ ^ 2 = 1 := by
        rw [Fin.sum_univ_three]
        simp only [w, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs]
        field_simp [hb.ne']
        linarith
      rw [hsum, sqrt_one]
    refine ⟨(θ, w), ⟨hθ, hw⟩, ?_⟩
    ext i
    have hrw : R3 + (R3 - 1) * ((ρ - R3) / (R3 - 1)) = ρ := by field_simp [hb.ne']; ring
    fin_cases i <;> simp [M3Param, w, hrw, hcos, hsin] <;> field_simp [hb.ne']
  · rintro ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
    simp only [M3, mem_ofPred_eq]
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at hw
    have hw1 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
      have hnn : 0 ≤ ∑ j : Fin 3, ‖w j‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hsq : ∑ j : Fin 3, ‖w j‖ ^ 2 = 1 := by
        calc ∑ j : Fin 3, ‖w j‖ ^ 2 = (√(∑ j : Fin 3, ‖w j‖ ^ 2)) ^ 2 := (sq_sqrt hnn).symm
          _ = 1 := by rw [hw, one_pow]
      rw [Fin.sum_univ_three] at hsq
      simpa [sq_abs] using hsq
    have hw0 : -1 ≤ w 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
    have hrad : 0 ≤ R3 + (R3 - 1) * w 0 := by nlinarith
    have hρ : √(((R3 + (R3 - 1) * w 0) * cos θ) ^ 2 + ((R3 + (R3 - 1) * w 0) * sin θ) ^ 2) =
        R3 + (R3 - 1) * w 0 := by
      have : ((R3 + (R3 - 1) * w 0) * cos θ) ^ 2 + ((R3 + (R3 - 1) * w 0) * sin θ) ^ 2 =
          (R3 + (R3 - 1) * w 0) ^ 2 := by
        calc _ = (R3 + (R3 - 1) * w 0) ^ 2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
          _ = _ := by rw [cos_sq_add_sin_sq, mul_one]
      rw [this, sqrt_sq hrad]
    change (√(((R3 + (R3 - 1) * w 0) * cos θ) ^ 2 + ((R3 + (R3 - 1) * w 0) * sin θ) ^ 2) - R3) ^ 2
      + ((R3 - 1) * w 1) ^ 2 + ((R3 - 1) * w 2) ^ 2 = (R3 - 1) ^ 2
    rw [hρ]
    calc (R3 + (R3 - 1) * w 0 - R3) ^ 2 + ((R3 - 1) * w 1) ^ 2 + ((R3 - 1) * w 2) ^ 2
        = (R3 - 1) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by ring
      _ = (R3 - 1) ^ 2 := by rw [hw1, mul_one]

lemma continuous_M3Param (R3 : ℝ) :
    Continuous (fun p : ℝ × Euclidean 3 => M3Param R3 p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)
  have hc : ∀ j : Fin 3, Continuous (fun p : ℝ × Euclidean 3 => p.2 j) :=
    fun j => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_snd
  fin_cases i
  · exact (continuous_const.add (continuous_const.mul (hc 0))).mul (continuous_cos.comp continuous_fst)
  · exact (continuous_const.add (continuous_const.mul (hc 0))).mul (continuous_sin.comp continuous_fst)
  · exact continuous_const.mul (hc 1)
  · exact continuous_const.mul (hc 2)

lemma isCompact_M3 (R3 : ℝ) (hR3 : 2 < R3) : IsCompact (M3 R3) := by
  rw [M3_eq_image R3 hR3]
  exact (isCompact_Icc.prod (isCompact_sphere 0 1)).image (continuous_M3Param R3)

lemma isConnected_M3 (R3 : ℝ) (hR3 : 2 < R3) : IsConnected (M3 R3) := by
  rw [M3_eq_image R3 hR3]
  have hs : IsConnected (Metric.sphere (0 : Euclidean 3) 1) :=
    isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 (by norm_num)
  exact (isConnected_Icc (by linarith [pi_pos])).prod hs |>.image _
    (continuous_M3Param R3).continuousOn

lemma M3_subset_ball (R3 : ℝ) (hR3 : 2 < R3) : M3 R3 ⊆ Metric.ball 0 (2 * R3) := by
  intro x hx
  simp only [M3, mem_ofPred_eq] at hx
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
  set ρ := √(x 0 ^ 2 + x 1 ^ 2)
  have hρ2 : x 0 ^ 2 + x 1 ^ 2 = ρ ^ 2 := (sq_sqrt (by positivity)).symm
  have hle : (ρ - R3) ^ 2 ≤ (R3 - 1) ^ 2 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have hρ_le : ρ ≤ 2 * R3 - 1 := by
    have := abs_le.1 (sq_le_sq.1 hle)
    rw [abs_of_pos (by linarith)] at this; linarith
  have hsum : ∑ i : Fin 4, ‖x i‖ ^ 2 < (2 * R3) ^ 2 := by
    rw [Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    have h1 : x 2 ^ 2 + x 3 ^ 2 = (R3 - 1) ^ 2 - (ρ - R3) ^ 2 := by linarith
    nlinarith [sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2)]
  exact (sqrt_lt' (by linarith)).2 hsum

lemma isLocalRegularZeroSet_M3 (R3 : ℝ) (hR3 : 2 < R3) : IsLocalRegularZeroSet (M3 R3) := by
  intro p hp
  simp only [M3, mem_ofPred_eq] at hp
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : Euclidean 4 => x i) :=
    fun i => (EuclideanSpace.proj i : Euclidean 4 →L[ℝ] ℝ).contDiff
  let U : Set (Euclidean 4) := {x | 0 < x 0 ^ 2 + x 1 ^ 2}
  let g : Euclidean 4 → ℝ :=
    fun x => (√(x 0 ^ 2 + x 1 ^ 2) - R3) ^ 2 + x 2 ^ 2 + x 3 ^ 2 - (R3 - 1) ^ 2
  have hUo : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  set ρ := √(p 0 ^ 2 + p 1 ^ 2)
  have hρ_ge : 1 ≤ ρ := by
    have hle : (ρ - R3) ^ 2 ≤ (R3 - 1) ^ 2 := by nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
    have := abs_le.1 (sq_le_sq.1 hle)
    rw [abs_of_pos (by linarith)] at this; linarith
  have hpU : p ∈ U := by
    change 0 < p 0 ^ 2 + p 1 ^ 2
    by_contra h
    have h0 : p 0 ^ 2 + p 1 ^ 2 = 0 := le_antisymm (not_lt.1 h) (by positivity)
    have : ρ = 0 := by simp [ρ, h0]
    linarith
  have hgs : ContDiffOn ℝ ∞ g U := by
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    have hsq : ContDiffAt ℝ ∞ (fun y : Euclidean 4 => y 0 ^ 2 + y 1 ^ 2) x :=
      ((hc 0).pow 2 |>.add ((hc 1).pow 2)).contDiffAt
    have hrt : ContDiffAt ℝ ∞ (fun y : Euclidean 4 => √(y 0 ^ 2 + y 1 ^ 2)) x :=
      (contDiffAt_sqrt (ne_of_gt hx)).comp x hsq
    exact (((hrt.sub contDiffAt_const).pow 2).add ((hc 2).pow 2).contDiffAt
      |>.add ((hc 3).pow 2).contDiffAt).sub contDiffAt_const
  refine ⟨U, g, hUo, hpU, hgs, fun x _ => by simp [M3, g, sub_eq_zero], ?_⟩
  -- Compute directional derivatives along coordinate basis vectors
  let pr : Fin 4 → Euclidean 4 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hproj : ∀ i : Fin 4, HasFDerivAt (fun x : Euclidean 4 => x i) (pr i) p :=
    fun i => (pr i).hasFDerivAt
  have hsq : HasFDerivAt (fun x : Euclidean 4 => x 0 ^ 2 + x 1 ^ 2)
      ((2 * p 0) • pr 0 + (2 * p 1) • pr 1) p := by
    refine (((hproj 0).pow 2).add ((hproj 1).pow 2)).congr_fderiv ?_
    ext v; simp [pr]
  have hrt : HasFDerivAt (fun x : Euclidean 4 => √(x 0 ^ 2 + x 1 ^ 2))
      ((1 / (2 * ρ)) • ((2 * p 0) • pr 0 + (2 * p 1) • pr 1)) p := by
    have h0 := (hasDerivAt_sqrt (ne_of_gt hpU)).comp_hasFDerivAt p hsq
    exact h0.congr_fderiv (by ext v; simp [pr, ρ])
  have hg_fd : HasFDerivAt g
      ((2 * (ρ - R3)) • ((1 / (2 * ρ)) • ((2 * p 0) • pr 0 + (2 * p 1) • pr 1)) +
        (2 * p 2) • pr 2 + (2 * p 3) • pr 3) p := by
    have h1 : HasFDerivAt (fun x : Euclidean 4 => (√(x 0 ^ 2 + x 1 ^ 2) - R3) ^ 2)
        ((2 * (ρ - R3)) • ((1 / (2 * ρ)) • ((2 * p 0) • pr 0 + (2 * p 1) • pr 1))) p := by
      refine ((hrt.sub_const R3).pow 2).congr_fderiv ?_
      ext v; simp [pr, ρ]
    have h2 : HasFDerivAt (fun x : Euclidean 4 => x 2 ^ 2) ((2 * p 2) • pr 2) p := by
      refine ((hproj 2).pow 2).congr_fderiv ?_; ext v; simp [pr]
    have h3 : HasFDerivAt (fun x : Euclidean 4 => x 3 ^ 2) ((2 * p 3) • pr 3) p := by
      refine ((hproj 3).pow 2).congr_fderiv ?_; ext v; simp [pr]
    simpa [g, add_assoc] using ((h1.add h2).add h3).sub_const ((R3 - 1) ^ 2)
  intro h0
  rw [hg_fd.fderiv] at h0
  have he : ∀ i : Fin 4, (fderiv ℝ g p) (EuclideanSpace.single i 1) = 0 := by
    intro i; rw [hg_fd.fderiv, h0]; rfl
  rw [hg_fd.fderiv] at he
  have hρ_pos : 0 < ρ := by linarith
  have h0' : 2 * (ρ - R3) * p 0 / ρ = 0 := by
    have := he 0; simp [pr] at this
    rcases this with h | h | h <;> simp [h]
  have h1' : 2 * (ρ - R3) * p 1 / ρ = 0 := by
    have := he 1; simp [pr] at this
    rcases this with h | h | h <;> simp [h]
  have h2' : p 2 = 0 := by have := he 2; simp [pr] at this; linarith
  have h3' : p 3 = 0 := by have := he 3; simp [pr] at this; linarith
  have hρR : ρ - R3 = 0 := by
    have ha : (ρ - R3) * p 0 = 0 := by
      have := (div_eq_zero_iff.1 h0').resolve_right hρ_pos.ne'; linarith
    have hb : (ρ - R3) * p 1 = 0 := by
      have := (div_eq_zero_iff.1 h1').resolve_right hρ_pos.ne'; linarith
    rcases eq_or_ne (ρ - R3) 0 with h | h
    · exact h
    · have hp0 : p 0 = 0 := (mul_eq_zero.1 ha).resolve_left h
      have hp1 : p 1 = 0 := (mul_eq_zero.1 hb).resolve_left h
      exfalso; change 0 < p 0 ^ 2 + p 1 ^ 2 at hpU; simp [hp0, hp1] at hpU
  rw [hρR, h2', h3'] at hp
  nlinarith

/-- Two-dimensional and three-dimensional reverse triangle inequality helper. -/
lemma sqrt_sub_sqrt_le_sqrt {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} :
    |√(a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) - √(b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2)| ≤
      √((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 + (a₃ - b₃) ^ 2) := by
  let u : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a₁, a₂, a₃]
  let v : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![b₁, b₂, b₃]
  have hu : ‖u‖ = √(a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by
    simp [u, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hv : ‖v‖ = √(b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) := by
    simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have huv : ‖u - v‖ = √((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 + (a₃ - b₃) ^ 2) := by
    simp [u, v, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  rw [← hu, ← hv, ← huv]
  exact abs_norm_sub_norm_le u v

lemma sqrt_sub_sqrt_le_sqrt2 {a₁ a₂ b₁ b₂ : ℝ} :
    |√(a₁ ^ 2 + a₂ ^ 2) - √(b₁ ^ 2 + b₂ ^ 2)| ≤ √((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) := by
  simpa using sqrt_sub_sqrt_le_sqrt (a₁ := a₁) (a₂ := a₂) (a₃ := 0)
    (b₁ := b₁) (b₂ := b₂) (b₃ := 0)

lemma infDist_M3 (R3 : ℝ) (hR3 : 2 < R3) (x : Euclidean 4) :
    infDist x (M3 R3) =
      |√((√(x 0 ^ 2 + x 1 ^ 2) - R3) ^ 2 + x 2 ^ 2 + x 3 ^ 2) - (R3 - 1)| := by
  have hb : 0 < R3 - 1 := by linarith
  set ρ := √(x 0 ^ 2 + x 1 ^ 2)
  set q := √((ρ - R3) ^ 2 + x 2 ^ 2 + x 3 ^ 2)
  apply le_antisymm
  · -- Construct explicit point `y ∈ M3 R3` with `dist x y = |q - (R3 - 1)|`
    obtain ⟨u₀, u₁, hu, hx0, hx1⟩ :
        ∃ u₀ u₁ : ℝ, u₀ ^ 2 + u₁ ^ 2 = 1 ∧ x 0 = ρ * u₀ ∧ x 1 = ρ * u₁ := by
      rcases eq_or_ne ρ 0 with h0 | h0
      · have : x 0 ^ 2 + x 1 ^ 2 = 0 := by
          have := congrArg (· ^ 2) h0; simpa [ρ, sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)] using this
        exact ⟨1, 0, by norm_num, by nlinarith, by nlinarith⟩
      · have hρp : 0 < ρ := lt_of_le_of_ne (sqrt_nonneg _) h0.symm
        refine ⟨x 0 / ρ, x 1 / ρ, ?_, (mul_div_cancel₀ _ h0).symm, (mul_div_cancel₀ _ h0).symm⟩
        field_simp [h0]
        exact (sq_sqrt (by positivity)).symm
    obtain ⟨w₀, w₁, w₂, hw, hdw0, hdw1, hdw2⟩ :
        ∃ w₀ w₁ w₂ : ℝ, w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 = 1 ∧
          ρ - R3 = q * w₀ ∧ x 2 = q * w₁ ∧ x 3 = q * w₂ := by
      rcases eq_or_ne q 0 with h0 | h0
      · have : (ρ - R3) ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 0 := by
          have := congrArg (· ^ 2) h0
          simpa [q, sq_sqrt (by positivity : 0 ≤ (ρ - R3) ^ 2 + x 2 ^ 2 + x 3 ^ 2)] using this
        exact ⟨1, 0, 0, by norm_num, by nlinarith, by nlinarith, by nlinarith⟩
      · refine ⟨(ρ - R3) / q, x 2 / q, x 3 / q, ?_, (mul_div_cancel₀ _ h0).symm,
          (mul_div_cancel₀ _ h0).symm, (mul_div_cancel₀ _ h0).symm⟩
        field_simp [h0]
        exact (sq_sqrt (by positivity)).symm
    set b := R3 - 1
    let y : Euclidean 4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      ![(R3 + b * w₀) * u₀, (R3 + b * w₀) * u₁, b * w₁, b * w₂]
    have hyM : y ∈ M3 R3 := by
      simp only [M3, mem_ofPred_eq]
      have hw0 : -1 ≤ w₀ := by nlinarith [sq_nonneg w₁, sq_nonneg w₂]
      have hrad : 0 ≤ R3 + b * w₀ := by nlinarith
      have hρy : √(((R3 + b * w₀) * u₀) ^ 2 + ((R3 + b * w₀) * u₁) ^ 2) = R3 + b * w₀ := by
        have : ((R3 + b * w₀) * u₀) ^ 2 + ((R3 + b * w₀) * u₁) ^ 2 = (R3 + b * w₀) ^ 2 := by
          calc _ = (R3 + b * w₀) ^ 2 * (u₀ ^ 2 + u₁ ^ 2) := by ring
            _ = _ := by rw [hu, mul_one]
        rw [this, sqrt_sq hrad]
      change (√(((R3 + b * w₀) * u₀) ^ 2 + ((R3 + b * w₀) * u₁) ^ 2) - R3) ^ 2 +
        (b * w₁) ^ 2 + (b * w₂) ^ 2 = b ^ 2
      rw [hρy]
      calc (R3 + b * w₀ - R3) ^ 2 + (b * w₁) ^ 2 + (b * w₂) ^ 2
          = b ^ 2 * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2) := by ring
        _ = b ^ 2 := by rw [hw, mul_one]
    refine le_trans (infDist_le_dist_of_mem hyM) (le_of_eq ?_)
    rw [EuclideanSpace.dist_eq]
    have hρeq : ρ = R3 + q * w₀ := by linarith
    have hsum : ∑ i : Fin 4, dist (x i) (y i) ^ 2 = (q - b) ^ 2 := by
      rw [Fin.sum_univ_four]
      simp only [Real.dist_eq, sq_abs, y, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [hx0, hx1, hρeq, hdw1, hdw2]
      calc ((R3 + q * w₀) * u₀ - (R3 + b * w₀) * u₀) ^ 2 +
            ((R3 + q * w₀) * u₁ - (R3 + b * w₀) * u₁) ^ 2 +
            (q * w₁ - b * w₁) ^ 2 + (q * w₂ - b * w₂) ^ 2
          = (q - b) ^ 2 * (w₀ ^ 2 * (u₀ ^ 2 + u₁ ^ 2) + w₁ ^ 2 + w₂ ^ 2) := by ring
        _ = (q - b) ^ 2 := by rw [hu, mul_one, hw, mul_one]
    rw [hsum, sqrt_sq_eq_abs]
  · refine (le_infDist (isConnected_M3 R3 hR3).nonempty).2 (fun y hy => ?_)
    simp only [M3, mem_ofPred_eq] at hy
    set ρy := √(y 0 ^ 2 + y 1 ^ 2)
    have h1 : |ρ - ρy| ≤ √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := sqrt_sub_sqrt_le_sqrt2
    have h1sq : ((ρ - R3) - (ρy - R3)) ^ 2 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      calc ((ρ - R3) - (ρy - R3)) ^ 2 = |ρ - ρy| ^ 2 := by rw [sq_abs]; ring
        _ ≤ (√((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := sq_sqrt (by positivity)
    have hqy : √((ρy - R3) ^ 2 + y 2 ^ 2 + y 3 ^ 2) = R3 - 1 := by
      rw [hy, sqrt_sq hb.le]
    calc |q - (R3 - 1)|
        = |√((ρ - R3) ^ 2 + x 2 ^ 2 + x 3 ^ 2) - √((ρy - R3) ^ 2 + y 2 ^ 2 + y 3 ^ 2)| := by
          rw [hqy]
      _ ≤ √(((ρ - R3) - (ρy - R3)) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) :=
          sqrt_sub_sqrt_le_sqrt
      _ ≤ √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) :=
          sqrt_le_sqrt (by linarith)
      _ = dist x y := by
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_four]
          simp only [Real.dist_eq, sq_abs]

/-- Elementary polynomial integral `∫ ρ in (R - d)..(R + d), ρ * (d^2 - (ρ - R)^2) = 4/3 * R * d^3`. -/
lemma integral_rho_cap_full (R d : ℝ) :
    ∫ ρ in (R - d)..(R + d), ρ * (d ^ 2 - (ρ - R) ^ 2) = 4 / 3 * R * d ^ 3 := by
  let F : ℝ → ℝ := fun ρ =>
    R * (d ^ 2 * (ρ - R) - (ρ - R) ^ 3 / 3) +
      (d ^ 2 * (ρ - R) ^ 2 / 2 - (ρ - R) ^ 4 / 4)
  have hF : ∀ ρ ∈ Set.uIcc (R - d) (R + d),
      HasDerivAt F (ρ * (d ^ 2 - (ρ - R) ^ 2)) ρ := by
    intro ρ _
    have hs : HasDerivAt (fun t => t - R) 1 ρ := (hasDerivAt_id ρ).sub_const R
    have h1 := ((hs.const_mul (d ^ 2)).sub ((hs.pow 3).div_const 3)).const_mul R
    have h2 := (((hs.pow 2).const_mul (d ^ 2)).div_const 2).sub ((hs.pow 4).div_const 4)
    refine (h1.add h2).congr_deriv ?_
    norm_num; ring
  have hc : Continuous (fun ρ => ρ * (d ^ 2 - (ρ - R) ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable _ _)]
  simp only [F]; ring

/-- Tail integral `∫ ρ in (R - a)..0, ρ * (a^2 - (ρ - R)^2) = -(R/3 * (a-R)^3 + 1/4 * (a-R)^4)`. -/
lemma integral_rho_cap_neg (R a : ℝ) :
    ∫ ρ in (R - a)..0, ρ * (a ^ 2 - (ρ - R) ^ 2) =
      -(R / 3 * (a - R) ^ 3 + 1 / 4 * (a - R) ^ 4) := by
  let F : ℝ → ℝ := fun ρ =>
    R * (a ^ 2 * (ρ - R) - (ρ - R) ^ 3 / 3) +
      (a ^ 2 * (ρ - R) ^ 2 / 2 - (ρ - R) ^ 4 / 4)
  have hF : ∀ ρ ∈ Set.uIcc (R - a) 0,
      HasDerivAt F (ρ * (a ^ 2 - (ρ - R) ^ 2)) ρ := by
    intro ρ _
    have hs : HasDerivAt (fun t => t - R) 1 ρ := (hasDerivAt_id ρ).sub_const R
    have h1 := ((hs.const_mul (a ^ 2)).sub ((hs.pow 3).div_const 3)).const_mul R
    have h2 := (((hs.pow 2).const_mul (a ^ 2)).div_const 2).sub ((hs.pow 4).div_const 4)
    refine (h1.add h2).congr_deriv ?_
    norm_num; ring
  have hc : Continuous (fun ρ => ρ * (a ^ 2 - (ρ - R) ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable _ _)]
  simp only [F]; ring

lemma integral_max_zero_cap (R d : ℝ) (hR : 0 < R) (hd : 0 < d) :
    ∫ ρ in Ioi (0 : ℝ), 2 * π ^ 2 * ρ * max 0 (d ^ 2 - (ρ - R) ^ 2) =
      8 / 3 * π ^ 2 * R * d ^ 3 +
        if R < d then 2 * π ^ 2 * (R / 3 * (d - R) ^ 3 + 1 / 4 * (d - R) ^ 4) else 0 := by
  set lo := max 0 (R - d)
  have hlo0 : 0 ≤ lo := le_max_left 0 _
  have hlohi : lo ≤ R + d := max_le (by linarith) (by linarith)
  let f : ℝ → ℝ := fun ρ => 2 * π ^ 2 * ρ * max 0 (d ^ 2 - (ρ - R) ^ 2)
  have hsupp : ∀ ρ ∈ Ioi (0 : ℝ), ρ ∉ Ioc lo (R + d) → f ρ = 0 := by
    intro ρ hρ hnot
    have hρ0 : 0 < ρ := hρ
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hnot
    have hneg : d ^ 2 - (ρ - R) ^ 2 ≤ 0 := by
      rcases hnot with h1 | h2
      · have hle : ρ ≤ R - d := by
          rcases le_total 0 (R - d) with h | h
          · have : lo = R - d := max_eq_right h; linarith
          · exfalso; have : lo = 0 := max_eq_left h; linarith
        nlinarith
      · nlinarith
    simp [f, max_eq_left hneg]
  have hon : ∀ ρ ∈ Ioc lo (R + d), f ρ = 2 * π ^ 2 * (ρ * (d ^ 2 - (ρ - R) ^ 2)) := by
    intro ρ ⟨h1, h2⟩
    have hge : R - d < ρ := lt_of_le_of_lt (le_max_right 0 _) h1
    have hpos : 0 ≤ d ^ 2 - (ρ - R) ^ 2 := by nlinarith
    rw [show f ρ = 2 * π ^ 2 * ρ * max 0 (d ^ 2 - (ρ - R) ^ 2) from rfl, max_eq_right hpos]
    ring
  have hcut : EqOn f ((Ioc lo (R + d)).indicator f) (Ioi 0) := by
    intro ρ hρ
    by_cases hm : ρ ∈ Ioc lo (R + d)
    · simp [hm]
    · simp [hm, hsupp ρ hρ hm]
  have hsub_oc : Ioc lo (R + d) ⊆ Ioi (0 : ℝ) := fun ρ hρ => lt_of_le_of_lt hlo0 hρ.1
  rw [setIntegral_congr_fun measurableSet_Ioi hcut,
    setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right hsub_oc,
    setIntegral_congr_fun measurableSet_Ioc hon,
    ← intervalIntegral.integral_of_le hlohi,
    intervalIntegral.integral_const_mul]
  by_cases hRd : R < d
  · rw [if_pos hRd]
    have hlo_eq : lo = 0 := max_eq_left (by linarith)
    rw [hlo_eq]
    have hc : Continuous (fun ρ => ρ * (d ^ 2 - (ρ - R) ^ 2)) := by fun_prop
    have hsplit : ∫ ρ in (R - d)..(R + d), ρ * (d ^ 2 - (ρ - R) ^ 2) =
        (∫ ρ in (R - d)..0, ρ * (d ^ 2 - (ρ - R) ^ 2)) +
          ∫ ρ in (0 : ℝ)..(R + d), ρ * (d ^ 2 - (ρ - R) ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
    rw [integral_rho_cap_full, integral_rho_cap_neg] at hsplit
    have h0 : ∫ ρ in (0 : ℝ)..(R + d), ρ * (d ^ 2 - (ρ - R) ^ 2) =
        4 / 3 * R * d ^ 3 + (R / 3 * (d - R) ^ 3 + 1 / 4 * (d - R) ^ 4) := by linarith
    rw [h0]; ring
  · rw [if_neg hRd]
    have hlo_eq : lo = R - d := max_eq_right (by linarith)
    rw [hlo_eq, integral_rho_cap_full]; ring

lemma tubeVolume_M3 (R3 r : ℝ) (hR3 : 3 < R3) (hr : r ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    tubeVolume (M3 R3) r =
      8 / 3 * π ^ 2 * R3 * ((R3 - 1 + r) ^ 3 - (R3 - 1 - r) ^ 3) +
        if 1 < r then π ^ 2 * (2 / 3 * R3 * (r - 1) ^ 3 + 1 / 2 * (r - 1) ^ 4) else 0 := by
  set b := R3 - 1
  set a := b + r
  set c := b - r
  have hr1 : 1 / 2 < r := hr.1
  have hr2 : r < 3 / 2 := hr.2
  have hc_pos : 0 < c := by simp [c, b]; linarith
  have ha_pos : 0 < a := by simp [a, b]; linarith
  have hca : c < a := by simp [a, c]; linarith
  have hcR : c < R3 := by simp [c, b]; linarith
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun p => (√(p.1.1 ^ 2 + p.1.2 ^ 2) - R3) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
  have hf_cont : Continuous f := by fun_prop
  let S22 : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | c ^ 2 < f p ∧ f p < a ^ 2}
  have hS22 : MeasurableSet S22 :=
    ((isOpen_lt continuous_const hf_cont).inter (isOpen_lt hf_cont continuous_const)).measurableSet
  have hpre : tubeNeighborhood (M3 R3) r = euc4To22 ⁻¹' S22 := by
    ext x
    have hmem : x ∈ euc4To22 ⁻¹' S22 ↔
        c ^ 2 < (√(x 0 ^ 2 + x 1 ^ 2) - R3) ^ 2 + x 2 ^ 2 + x 3 ^ 2 ∧
        (√(x 0 ^ 2 + x 1 ^ 2) - R3) ^ 2 + x 2 ^ 2 + x 3 ^ 2 < a ^ 2 := Iff.rfl
    rw [hmem, tubeNeighborhood, mem_ofPred_eq, infDist_M3 R3 (by linarith)]
    set Q := (√(x 0 ^ 2 + x 1 ^ 2) - R3) ^ 2 + x 2 ^ 2 + x 3 ^ 2
    have hQ : 0 ≤ Q := by positivity
    rw [abs_lt]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : c < √Q := by simp [c, b]; linarith
      have h2' : √Q < a := by simp [a, b]; linarith
      exact ⟨by calc c ^ 2 < (√Q) ^ 2 := sq_lt_sq' (by linarith) h1'
                  _ = Q := sq_sqrt hQ,
             by calc Q = (√Q) ^ 2 := (sq_sqrt hQ).symm
                  _ < a ^ 2 := sq_lt_sq' (by linarith [sqrt_nonneg Q]) h2'⟩
    · rintro ⟨h1, h2⟩
      have h1' : c < √Q := by rw [← sqrt_sq hc_pos.le]; exact sqrt_lt_sqrt (sq_nonneg _) h1
      have h2' : √Q < a := by rw [← sqrt_sq ha_pos.le]; exact sqrt_lt_sqrt hQ h2
      exact ⟨by simp [c, b] at h1'; linarith, by simp [a, b] at h2'; linarith⟩
  have hvol : volume (tubeNeighborhood (M3 R3) r) = volume S22 := by
    rw [hpre]; exact measurePreserving_euc4To22.measure_preimage hS22.nullMeasurableSet
  have hprod : volume S22 = ∫⁻ q : ℝ × ℝ, volume (Prod.mk q ⁻¹' S22) := by
    rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), MeasureTheory.Measure.prod_apply hS22]
  have hslice : ∀ q : ℝ × ℝ, volume (Prod.mk q ⁻¹' S22) =
      ENNReal.ofReal (π * (max 0 (a ^ 2 - (√(q.1 ^ 2 + q.2 ^ 2) - R3) ^ 2) -
        max 0 (c ^ 2 - (√(q.1 ^ 2 + q.2 ^ 2) - R3) ^ 2))) := by
    intro q
    set d2 := (√(q.1 ^ 2 + q.2 ^ 2) - R3) ^ 2
    have hset : Prod.mk q ⁻¹' S22 =
        {w : ℝ × ℝ | c ^ 2 - d2 < w.1 ^ 2 + w.2 ^ 2 ∧ w.1 ^ 2 + w.2 ^ 2 < a ^ 2 - d2} := by
      ext w; simp only [mem_preimage, S22, f, mem_ofPred_eq, d2]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
    rw [hset, volume_annulus_r2]
  let g : ℝ → ℝ := fun ρ =>
    2 * π ^ 2 * ρ * max 0 (a ^ 2 - (ρ - R3) ^ 2) -
      2 * π ^ 2 * ρ * max 0 (c ^ 2 - (ρ - R3) ^ 2)
  have hgnn : ∀ ρ ∈ Ioi (0 : ℝ), 0 ≤ g ρ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hρ
    have hle : max 0 (c ^ 2 - (ρ - R3) ^ 2) ≤ max 0 (a ^ 2 - (ρ - R3) ^ 2) :=
      max_le_max_left 0 (by nlinarith)
    exact sub_nonneg.2 (mul_le_mul_of_nonneg_left hle (by positivity))
  have hint_d : ∀ d : ℝ, 0 < d →
      IntegrableOn (fun ρ => 2 * π ^ 2 * ρ * max 0 (d ^ 2 - (ρ - R3) ^ 2)) (Ioi 0) := by
    intro d hd
    have hcont : Continuous (fun ρ => 2 * π ^ 2 * ρ * max 0 (d ^ 2 - (ρ - R3) ^ 2)) := by fun_prop
    have hi : IntegrableOn (fun ρ => 2 * π ^ 2 * ρ * max 0 (d ^ 2 - (ρ - R3) ^ 2))
        (Ioc 0 (R3 + d)) := hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← integrable_indicator_iff measurableSet_Ioc] at hi
    refine hi.integrableOn.congr_fun (fun ρ hρ => ?_) measurableSet_Ioi
    have hρ0 : 0 < ρ := hρ
    by_cases hm : ρ ∈ Ioc 0 (R3 + d)
    · simp [hm]
    · have hgt : R3 + d < ρ := by simp only [mem_Ioc, hρ0, true_and, not_le] at hm; exact hm
      have hneg : d ^ 2 - (ρ - R3) ^ 2 ≤ 0 := by nlinarith
      simp [hm, max_eq_left hneg]
  have hvol_eq : volume S22 = ENNReal.ofReal (∫ ρ in Ioi (0 : ℝ), g ρ) := by
    rw [hprod]
    let gf : ℝ → ℝ≥0∞ := fun ρ => ENNReal.ofReal (π *
      (max 0 (a ^ 2 - (ρ - R3) ^ 2) - max 0 (c ^ 2 - (ρ - R3) ^ 2)))
    simp_rw [show ∀ q : ℝ × ℝ, volume (Prod.mk q ⁻¹' S22) = gf (√(q.1 ^ 2 + q.2 ^ 2)) from hslice]
    rw [lintegral_radial_r2 gf (by fun_prop)]
    have h2 : ∀ ρ ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (2 * π * ρ) *
          ENNReal.ofReal (π * (max 0 (a ^ 2 - (ρ - R3) ^ 2) - max 0 (c ^ 2 - (ρ - R3) ^ 2))) =
          ENNReal.ofReal (g ρ) := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hρ
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; simp only [g]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi h2,
      ← ofReal_integral_eq_lintegral_ofReal (f := g) ((hint_d a ha_pos).sub (hint_d c hc_pos))
        (ae_restrict_of_forall_mem measurableSet_Ioi hgnn)]
  rw [tubeVolume, Measure.real, hvol, hvol_eq,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi hgnn),
    show ∫ ρ in Ioi (0 : ℝ), g ρ =
      (∫ ρ in Ioi (0 : ℝ), 2 * π ^ 2 * ρ * max 0 (a ^ 2 - (ρ - R3) ^ 2)) -
        ∫ ρ in Ioi (0 : ℝ), 2 * π ^ 2 * ρ * max 0 (c ^ 2 - (ρ - R3) ^ 2) from
      integral_sub (hint_d a ha_pos) (hint_d c hc_pos),
    integral_max_zero_cap R3 a (by linarith) ha_pos,
    integral_max_zero_cap R3 c (by linarith) hc_pos,
    if_neg (not_lt.2 hcR.le)]
  have haiff : R3 < a ↔ 1 < r := ⟨fun h => by simp [a, b] at h; linarith,
    fun h => by simp [a, b]; linarith⟩
  have hasub : a - R3 = r - 1 := by simp [a, b]; ring
  have hcube : ((R3 - 1 + r) ^ 3 - (R3 - 1 - r) ^ 3) = a ^ 3 - c ^ 3 := rfl
  rw [hcube]
  by_cases h1r : 1 < r
  · rw [if_pos (haiff.2 h1r), if_pos h1r, hasub]; ring
  · rw [if_neg (fun h => h1r (haiff.1 h)), if_neg h1r]; ring

/-! ### Section 4: Piece 2 — Two colliding tubes `M₂(R₂)` -/

def M2Single (c0 R2 : ℝ) : Set (Euclidean 4) :=
  {x | (x 0 - c0) ^ 2 + (√(x 1 ^ 2 + x 2 ^ 2) - R2) ^ 2 + x 3 ^ 2 = 4}

def M2 (R2 : ℝ) : Set (Euclidean 4) := M2Single (-3) R2 ∪ M2Single 3 R2

noncomputable def M2SingleParam (c0 R2 : ℝ) (θ : ℝ) (w : Euclidean 3) : Euclidean 4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![c0 + 2 * w 0, (R2 + 2 * w 1) * cos θ,
    (R2 + 2 * w 1) * sin θ, 2 * w 2]

lemma M2Single_eq_image (c0 R2 : ℝ) (hR2 : 4 < R2) :
    M2Single c0 R2 = (fun p : ℝ × Euclidean 3 => M2SingleParam c0 R2 p.1 p.2) ''
      (Icc (-π) π ×ˢ Metric.sphere (0 : Euclidean 3) 1) := by
  ext x
  constructor
  · intro hx
    simp only [M2Single, mem_ofPred_eq] at hx
    set ρ := √(x 1 ^ 2 + x 2 ^ 2)
    have hρ_ge : 2 < ρ := by
      have hle : (ρ - R2) ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg (x 0 - c0), sq_nonneg (x 3)]
      have := abs_le.1 (sq_le_sq.1 hle); norm_num at this; linarith
    set θ := Complex.arg ⟨x 1, x 2⟩
    have hθ : θ ∈ Icc (-π) π := ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have hnorm : ‖(⟨x 1, x 2⟩ : ℂ)‖ = ρ := by
      simp [ρ, Complex.norm_def, Complex.normSq_apply, sq]
    let w : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![(x 0 - c0) / 2, (ρ - R2) / 2, x 3 / 2]
    have hw : w ∈ Metric.sphere (0 : Euclidean 3) 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have : 2 ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) = 4 := by
        simp only [w, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linarith
      have h1 : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 = 1 := by
        simp only [Real.norm_eq_abs, sq_abs]; linarith
      rw [h1, sqrt_one]
    refine ⟨(θ, w), ⟨hθ, hw⟩, ?_⟩
    have hcos : ρ * cos θ = x 1 := by rw [← hnorm, Complex.norm_mul_cos_arg]
    have hsin : ρ * sin θ = x 2 := by rw [← hnorm, Complex.norm_mul_sin_arg]
    ext i
    fin_cases i
    · simp [M2SingleParam, w]; ring
    · simp [M2SingleParam, w]; linarith [hcos]
    · simp [M2SingleParam, w]; linarith [hsin]
    · simp [M2SingleParam, w]; ring
  · rintro ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
    simp only [M2Single, mem_ofPred_eq]
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at hw
    have hw1 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
      have hsq : ∑ j : Fin 3, ‖w j‖ ^ 2 = 1 := by
        calc _ = (√(∑ j : Fin 3, ‖w j‖ ^ 2)) ^ 2 := (sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
          _ = 1 := by rw [hw, one_pow]
      rw [Fin.sum_univ_three] at hsq; simpa [sq_abs] using hsq
    have hrad : 0 ≤ R2 + 2 * w 1 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 2)]
    have hρ : √(((R2 + 2 * w 1) * cos θ) ^ 2 + ((R2 + 2 * w 1) * sin θ) ^ 2) = R2 + 2 * w 1 := by
      have : ((R2 + 2 * w 1) * cos θ) ^ 2 + ((R2 + 2 * w 1) * sin θ) ^ 2 = (R2 + 2 * w 1) ^ 2 := by
        calc _ = (R2 + 2 * w 1) ^ 2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
          _ = _ := by rw [cos_sq_add_sin_sq, mul_one]
      rw [this, sqrt_sq hrad]
    change (c0 + 2 * w 0 - c0) ^ 2 +
      (√(((R2 + 2 * w 1) * cos θ) ^ 2 + ((R2 + 2 * w 1) * sin θ) ^ 2) - R2) ^ 2 +
      (2 * w 2) ^ 2 = 4
    rw [hρ]; linarith

lemma continuous_M2SingleParam (c0 R2 : ℝ) :
    Continuous (fun p : ℝ × Euclidean 3 => M2SingleParam c0 R2 p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)
  have hc : ∀ j : Fin 3, Continuous (fun p : ℝ × Euclidean 3 => p.2 j) :=
    fun j => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_snd
  fin_cases i
  · exact continuous_const.add (continuous_const.mul (hc 0))
  · exact (continuous_const.add (continuous_const.mul (hc 1))).mul (continuous_cos.comp continuous_fst)
  · exact (continuous_const.add (continuous_const.mul (hc 1))).mul (continuous_sin.comp continuous_fst)
  · exact continuous_const.mul (hc 2)

lemma isCompact_M2Single (c0 R2 : ℝ) (hR2 : 4 < R2) : IsCompact (M2Single c0 R2) := by
  rw [M2Single_eq_image c0 R2 hR2]
  exact (isCompact_Icc.prod (isCompact_sphere 0 1)).image (continuous_M2SingleParam c0 R2)

lemma isConnected_M2Single (c0 R2 : ℝ) (hR2 : 4 < R2) : IsConnected (M2Single c0 R2) := by
  rw [M2Single_eq_image c0 R2 hR2]
  have hs : IsConnected (Metric.sphere (0 : Euclidean 3) 1) :=
    isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 (by norm_num)
  exact ((isConnected_Icc (by linarith [pi_pos])).prod hs).image _
    (continuous_M2SingleParam c0 R2).continuousOn

lemma isCompact_M2 (R2 : ℝ) (hR2 : 4 < R2) : IsCompact (M2 R2) :=
  (isCompact_M2Single (-3) R2 hR2).union (isCompact_M2Single 3 R2 hR2)

lemma M2_subset_ball (R2 : ℝ) (hR2 : 4 < R2) : M2 R2 ⊆ Metric.ball 0 (R2 + 10) := by
  have hsub : ∀ c0 : ℝ, |c0| ≤ 3 → M2Single c0 R2 ⊆ Metric.ball 0 (R2 + 10) := by
    intro c0 hc0 x hx
    simp only [M2Single, mem_ofPred_eq] at hx
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
    set ρ := √(x 1 ^ 2 + x 2 ^ 2)
    have hρ2 : x 1 ^ 2 + x 2 ^ 2 = ρ ^ 2 := (sq_sqrt (by positivity)).symm
    have hρ_le : ρ ≤ R2 + 2 := by
      have := abs_le.1 (sq_le_sq.1 (show (ρ - R2) ^ 2 ≤ 2 ^ 2 by
        nlinarith [sq_nonneg (x 0 - c0), sq_nonneg (x 3)]))
      norm_num at this; linarith
    have hx0 : -2 ≤ x 0 - c0 ∧ x 0 - c0 ≤ 2 := by
      have := abs_le.1 (sq_le_sq.1 (show (x 0 - c0) ^ 2 ≤ 2 ^ 2 by
        nlinarith [sq_nonneg (ρ - R2), sq_nonneg (x 3)]))
      norm_num at this; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hx0' : -5 ≤ x 0 ∧ x 0 ≤ 5 := by
      have hc := abs_le.1 hc0; exact ⟨by linarith, by linarith⟩
    refine (sqrt_lt' (by linarith)).2 ?_
    rw [Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    have : x 0 ^ 2 ≤ 25 := by nlinarith
    nlinarith [sqrt_nonneg (x 1 ^ 2 + x 2 ^ 2), sq_nonneg (ρ - R2), sq_nonneg (x 0 - c0)]
  rintro x (hx | hx)
  · exact hsub (-3) (by norm_num) hx
  · exact hsub 3 (by norm_num) hx

lemma isLocalRegularZeroSet_M2Single (c0 R2 : ℝ) (hR2 : 4 < R2) :
    IsLocalRegularZeroSet (M2Single c0 R2) := by
  intro p hp
  simp only [M2Single, mem_ofPred_eq] at hp
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : Euclidean 4 => x i) :=
    fun i => (EuclideanSpace.proj i : Euclidean 4 →L[ℝ] ℝ).contDiff
  let U : Set (Euclidean 4) := {x | 0 < x 1 ^ 2 + x 2 ^ 2}
  let g : Euclidean 4 → ℝ :=
    fun x => (x 0 - c0) ^ 2 + (√(x 1 ^ 2 + x 2 ^ 2) - R2) ^ 2 + x 3 ^ 2 - 4
  have hUo : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  set ρ := √(p 1 ^ 2 + p 2 ^ 2)
  have hρ_ge : 2 < ρ := by
    have := abs_le.1 (sq_le_sq.1 (show (ρ - R2) ^ 2 ≤ 2 ^ 2 by nlinarith [sq_nonneg (p 0 - c0), sq_nonneg (p 3)]))
    norm_num at this; linarith
  have hpU : p ∈ U := by
    change 0 < p 1 ^ 2 + p 2 ^ 2
    by_contra h
    have h0 : p 1 ^ 2 + p 2 ^ 2 = 0 := le_antisymm (not_lt.1 h) (by positivity)
    have : ρ = 0 := by simp [ρ, h0]
    linarith
  have hgs : ContDiffOn ℝ ∞ g U := by
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    have hrt : ContDiffAt ℝ ∞ (fun y : Euclidean 4 => √(y 1 ^ 2 + y 2 ^ 2)) x :=
      (contDiffAt_sqrt (ne_of_gt hx)).comp x (((hc 1).pow 2 |>.add ((hc 2).pow 2)).contDiffAt)
    exact ((((hc 0).sub contDiff_const).pow 2).contDiffAt.add ((hrt.sub contDiffAt_const).pow 2)
      |>.add ((hc 3).pow 2).contDiffAt).sub contDiffAt_const
  refine ⟨U, g, hUo, hpU, hgs, fun x _ => by simp [M2Single, g, sub_eq_zero], ?_⟩
  let pr : Fin 4 → Euclidean 4 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hproj : ∀ i : Fin 4, HasFDerivAt (fun x : Euclidean 4 => x i) (pr i) p :=
    fun i => (pr i).hasFDerivAt
  have hsq : HasFDerivAt (fun x : Euclidean 4 => x 1 ^ 2 + x 2 ^ 2)
      ((2 * p 1) • pr 1 + (2 * p 2) • pr 2) p := by
    refine (((hproj 1).pow 2).add ((hproj 2).pow 2)).congr_fderiv ?_; ext v; simp [pr]
  have hrt : HasFDerivAt (fun x : Euclidean 4 => √(x 1 ^ 2 + x 2 ^ 2))
      ((1 / (2 * ρ)) • ((2 * p 1) • pr 1 + (2 * p 2) • pr 2)) p := by
    have h0 := (hasDerivAt_sqrt (ne_of_gt hpU)).comp_hasFDerivAt p hsq
    exact h0.congr_fderiv (by ext v; simp [pr, ρ])
  have hg_fd : HasFDerivAt g
      ((2 * (p 0 - c0)) • pr 0 +
        (2 * (ρ - R2)) • ((1 / (2 * ρ)) • ((2 * p 1) • pr 1 + (2 * p 2) • pr 2)) +
        (2 * p 3) • pr 3) p := by
    have h0 : HasFDerivAt (fun x : Euclidean 4 => (x 0 - c0) ^ 2)
        ((2 * (p 0 - c0)) • pr 0) p := by
      refine (((hproj 0).sub_const c0).pow 2).congr_fderiv ?_; ext v; simp [pr]
    have h1 : HasFDerivAt (fun x : Euclidean 4 => (√(x 1 ^ 2 + x 2 ^ 2) - R2) ^ 2)
        ((2 * (ρ - R2)) • ((1 / (2 * ρ)) • ((2 * p 1) • pr 1 + (2 * p 2) • pr 2))) p := by
      refine ((hrt.sub_const R2).pow 2).congr_fderiv ?_; ext v; simp [pr, ρ]
    have h3 : HasFDerivAt (fun x : Euclidean 4 => x 3 ^ 2) ((2 * p 3) • pr 3) p := by
      refine ((hproj 3).pow 2).congr_fderiv ?_; ext v; simp [pr]
    simpa [g, add_assoc] using ((h0.add h1).add h3).sub_const 4
  intro h0
  have he : ∀ i : Fin 4, fderiv ℝ g p (EuclideanSpace.single i 1) = 0 := by
    intro i; rw [h0]; rfl
  rw [hg_fd.fderiv] at he
  have hρ_pos : 0 < ρ := by linarith
  have hp0 : p 0 - c0 = 0 := by have := he 0; simp [pr] at this; linarith
  have hp3 : p 3 = 0 := by have := he 3; simp [pr] at this; linarith
  have h1' : (ρ - R2) * p 1 = 0 := by
    have := he 1; simp [pr] at this
    rcases this with h | h | h
    · simp [h]
    · linarith
    · simp [h]
  have h2' : (ρ - R2) * p 2 = 0 := by
    have := he 2; simp [pr] at this
    rcases this with h | h | h
    · simp [h]
    · linarith
    · simp [h]
  have hρR : ρ - R2 = 0 := by
    by_contra h
    have q1 : p 1 = 0 := (mul_eq_zero.1 h1').resolve_left h
    have q2 : p 2 = 0 := (mul_eq_zero.1 h2').resolve_left h
    change 0 < p 1 ^ 2 + p 2 ^ 2 at hpU; simp [q1, q2] at hpU
  rw [hp0, hρR, hp3] at hp; norm_num at hp

lemma isLocalRegularZeroSet_M2 (R2 : ℝ) (hR2 : 4 < R2) : IsLocalRegularZeroSet (M2 R2) := by
  refine isLocalRegularZeroSet_union (isCompact_M2Single (-3) R2 hR2).isClosed
    (isCompact_M2Single 3 R2 hR2).isClosed ?_
    (isLocalRegularZeroSet_M2Single (-3) R2 hR2) (isLocalRegularZeroSet_M2Single 3 R2 hR2)
  rw [Set.disjoint_left]
  intro x h1 h2
  simp only [M2Single, mem_ofPred_eq] at h1 h2
  nlinarith [sq_nonneg (√(x 1 ^ 2 + x 2 ^ 2) - R2), sq_nonneg (x 3)]

lemma infDist_M2Single (c0 R2 : ℝ) (hR2 : 4 < R2) (x : Euclidean 4) :
    infDist x (M2Single c0 R2) =
      |√((x 0 - c0) ^ 2 + (√(x 1 ^ 2 + x 2 ^ 2) - R2) ^ 2 + x 3 ^ 2) - 2| := by
  set ρ := √(x 1 ^ 2 + x 2 ^ 2)
  set q := √((x 0 - c0) ^ 2 + (ρ - R2) ^ 2 + x 3 ^ 2)
  apply le_antisymm
  · obtain ⟨u₀, u₁, hu, hx1, hx2⟩ :
        ∃ u₀ u₁ : ℝ, u₀ ^ 2 + u₁ ^ 2 = 1 ∧ x 1 = ρ * u₀ ∧ x 2 = ρ * u₁ := by
      rcases eq_or_ne ρ 0 with h0 | h0
      · have : x 1 ^ 2 + x 2 ^ 2 = 0 := by
          have := congrArg (· ^ 2) h0
          simpa [ρ, sq_sqrt (by positivity : 0 ≤ x 1 ^ 2 + x 2 ^ 2)] using this
        exact ⟨1, 0, by norm_num, by nlinarith, by nlinarith⟩
      · refine ⟨x 1 / ρ, x 2 / ρ, ?_, (mul_div_cancel₀ _ h0).symm, (mul_div_cancel₀ _ h0).symm⟩
        field_simp [h0]; exact (sq_sqrt (by positivity)).symm
    obtain ⟨w₀, w₁, w₂, hw, hdw0, hdw1, hdw2⟩ :
        ∃ w₀ w₁ w₂ : ℝ, w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 = 1 ∧
          x 0 - c0 = q * w₀ ∧ ρ - R2 = q * w₁ ∧ x 3 = q * w₂ := by
      rcases eq_or_ne q 0 with h0 | h0
      · have : (x 0 - c0) ^ 2 + (ρ - R2) ^ 2 + x 3 ^ 2 = 0 := by
          have := congrArg (· ^ 2) h0
          simpa [q, sq_sqrt (by positivity : 0 ≤ (x 0 - c0) ^ 2 + (ρ - R2) ^ 2 + x 3 ^ 2)] using this
        exact ⟨1, 0, 0, by norm_num, by nlinarith, by nlinarith, by nlinarith⟩
      · refine ⟨(x 0 - c0) / q, (ρ - R2) / q, x 3 / q, ?_, (mul_div_cancel₀ _ h0).symm,
          (mul_div_cancel₀ _ h0).symm, (mul_div_cancel₀ _ h0).symm⟩
        field_simp [h0]; exact (sq_sqrt (by positivity)).symm
    let y : Euclidean 4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      ![c0 + 2 * w₀, (R2 + 2 * w₁) * u₀, (R2 + 2 * w₁) * u₁, 2 * w₂]
    have hyM : y ∈ M2Single c0 R2 := by
      simp only [M2Single, mem_ofPred_eq]
      have hrad : 0 ≤ R2 + 2 * w₁ := by nlinarith [sq_nonneg w₀, sq_nonneg w₂]
      have hρy : √(((R2 + 2 * w₁) * u₀) ^ 2 + ((R2 + 2 * w₁) * u₁) ^ 2) = R2 + 2 * w₁ := by
        have : ((R2 + 2 * w₁) * u₀) ^ 2 + ((R2 + 2 * w₁) * u₁) ^ 2 = (R2 + 2 * w₁) ^ 2 := by
          calc _ = (R2 + 2 * w₁) ^ 2 * (u₀ ^ 2 + u₁ ^ 2) := by ring
            _ = _ := by rw [hu, mul_one]
        rw [this, sqrt_sq hrad]
      change (c0 + 2 * w₀ - c0) ^ 2 +
        (√(((R2 + 2 * w₁) * u₀) ^ 2 + ((R2 + 2 * w₁) * u₁) ^ 2) - R2) ^ 2 +
        (2 * w₂) ^ 2 = 4
      rw [hρy]; linarith
    refine le_trans (infDist_le_dist_of_mem hyM) (le_of_eq ?_)
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_four]
    simp only [Real.dist_eq, sq_abs]
    have hx0 : x 0 = c0 + q * w₀ := by linarith
    have hρeq : ρ = R2 + q * w₁ := by linarith
    have hsum : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 =
        (q - 2) ^ 2 := by
      simp only [y, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hx0, hx1, hx2, hρeq, hdw2]
      calc (c0 + q * w₀ - (c0 + 2 * w₀)) ^ 2 +
            ((R2 + q * w₁) * u₀ - (R2 + 2 * w₁) * u₀) ^ 2 +
            ((R2 + q * w₁) * u₁ - (R2 + 2 * w₁) * u₁) ^ 2 + (q * w₂ - 2 * w₂) ^ 2
          = (q - 2) ^ 2 * (w₀ ^ 2 + w₁ ^ 2 * (u₀ ^ 2 + u₁ ^ 2) + w₂ ^ 2) := by ring
        _ = (q - 2) ^ 2 := by rw [hu, mul_one, hw, mul_one]
    rw [hsum, sqrt_sq_eq_abs]
  · refine (le_infDist (isConnected_M2Single c0 R2 hR2).nonempty).2 (fun y hy => ?_)
    simp only [M2Single, mem_ofPred_eq] at hy
    set ρy := √(y 1 ^ 2 + y 2 ^ 2)
    have h1 : |ρ - ρy| ≤ √((x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) := sqrt_sub_sqrt_le_sqrt2
    have h1sq : ((ρ - R2) - (ρy - R2)) ^ 2 ≤ (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
      calc ((ρ - R2) - (ρy - R2)) ^ 2 = |ρ - ρy| ^ 2 := by rw [sq_abs]; ring
        _ ≤ (√((x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := sq_sqrt (by positivity)
    have hqy : √((y 0 - c0) ^ 2 + (ρy - R2) ^ 2 + y 3 ^ 2) = 2 := by
      rw [hy]; norm_num
    calc |q - 2|
        = |√((x 0 - c0) ^ 2 + (ρ - R2) ^ 2 + x 3 ^ 2) -
            √((y 0 - c0) ^ 2 + (ρy - R2) ^ 2 + y 3 ^ 2)| := by rw [hqy]
      _ ≤ √(((x 0 - c0) - (y 0 - c0)) ^ 2 + ((ρ - R2) - (ρy - R2)) ^ 2 + (x 3 - y 3) ^ 2) :=
          sqrt_sub_sqrt_le_sqrt
      _ ≤ √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) :=
          sqrt_le_sqrt (by linarith)
      _ = dist x y := by
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_four]
          simp only [Real.dist_eq, sq_abs]

/-- Measure of the toroidal slice `{(u, w) ∈ ℝ² × ℝ | (‖u‖ - R)^2 + w^2 < U}` for `U < R^2`. -/
lemma volume_torus_slice (R U : ℝ) (hR : 0 < R) (hUR : U < R ^ 2) :
    volume {p : (ℝ × ℝ) × ℝ | (√(p.1.1 ^ 2 + p.1.2 ^ 2) - R) ^ 2 + p.2 ^ 2 < U} =
      ENNReal.ofReal (2 * π ^ 2 * R * max 0 U) := by
  let S : Set ((ℝ × ℝ) × ℝ) := {p | (√(p.1.1 ^ 2 + p.1.2 ^ 2) - R) ^ 2 + p.2 ^ 2 < U}
  have hS : MeasurableSet S :=
    (isOpen_lt (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ =>
      (√(p.1.1 ^ 2 + p.1.2 ^ 2) - R) ^ 2 + p.2 ^ 2) continuous_const).measurableSet
  rw [show volume S = ∫⁻ q : ℝ × ℝ, volume (Prod.mk q ⁻¹' S) from Measure.prod_apply hS]
  let gslice : ℝ → ℝ≥0∞ := fun ρ => ENNReal.ofReal (2 * √(max 0 (U - (ρ - R) ^ 2)))
  have hslice : ∀ q : ℝ × ℝ, volume (Prod.mk q ⁻¹' S) = gslice (√(q.1 ^ 2 + q.2 ^ 2)) := by
    intro q
    set d := U - (√(q.1 ^ 2 + q.2 ^ 2) - R) ^ 2
    rcases le_or_gt d 0 with hd | hd
    · have hemp : Prod.mk q ⁻¹' S = ∅ := by
        ext w; simp only [mem_preimage, S, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        have : U - (√(q.1 ^ 2 + q.2 ^ 2) - R) ^ 2 ≤ 0 := hd
        nlinarith [sq_nonneg w]
      have hmx : max 0 (U - (√(q.1 ^ 2 + q.2 ^ 2) - R) ^ 2) = 0 := max_eq_left hd
      simp [hemp, gslice, hmx]
    · have heq : Prod.mk q ⁻¹' S = Ioo (-√d) (√d) := by
        ext w
        simp only [mem_preimage, S, mem_ofPred_eq, mem_Ioo]
        have hiff : w ^ 2 < d ↔ -√d < w ∧ w < √d := by
          rw [← abs_lt]
          constructor
          · intro hw; rw [← sqrt_sq_eq_abs]; exact (sqrt_lt_sqrt (sq_nonneg w) hw)
          · intro hw
            calc w ^ 2 = |w| ^ 2 := (sq_abs w).symm
              _ < (√d) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg w, sqrt_nonneg d]) hw
              _ = d := sq_sqrt hd.le
        rw [← hiff]
        exact ⟨fun h => by simp [d]; linarith, fun h => by simp [d] at h; linarith⟩
      have hmx : max 0 (U - (√(q.1 ^ 2 + q.2 ^ 2) - R) ^ 2) = d := max_eq_right hd.le
      rw [heq, Real.volume_Ioo, show √d - -√d = 2 * √d by ring]
      simp [gslice, hmx]
  simp_rw [hslice]
  rw [lintegral_radial_r2 gslice (by fun_prop)]
  rcases le_or_gt U 0 with hU | hU
  · have h0 : ∀ ρ ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (2 * π * ρ) * gslice ρ = 0 := by
      intro ρ _
      have : U - (ρ - R) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (ρ - R)]
      simp [gslice, max_eq_left this]
    rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero, max_eq_left hU, mul_zero,
      ENNReal.ofReal_zero]
  · set s := √U
    have hs : 0 < s := sqrt_pos.2 hU
    have hs2 : s ^ 2 = U := sq_sqrt hU.le
    have hsR : s < R := by rw [← sqrt_sq hR.le]; exact sqrt_lt_sqrt hU.le hUR
    have hfn : ∀ ρ ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (2 * π * ρ) * gslice ρ =
          (Ioc (R - s) (R + s)).indicator
            (fun r => ENNReal.ofReal (4 * π * r * √(s ^ 2 - (r - R) ^ 2))) ρ := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hρ
      simp only [gslice]
      rw [← ENNReal.ofReal_mul (by positivity)]
      by_cases hm : ρ ∈ Ioc (R - s) (R + s)
      · have hnn : 0 ≤ U - (ρ - R) ^ 2 := by rw [← hs2]; nlinarith [hm.1, hm.2]
        rw [indicator_of_mem hm, max_eq_right hnn, hs2]
        congr 1; ring
      · have hnp : U - (ρ - R) ^ 2 ≤ 0 := by
          rw [← hs2]
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at hm
          rcases hm with h1 | h2
          · have : s ≤ R - ρ := by linarith
            nlinarith
          · have : s < ρ - R := by linarith
            nlinarith
        rw [indicator_of_notMem hm, max_eq_left hnp, sqrt_zero, mul_zero, mul_zero,
          ENNReal.ofReal_zero]
    have hsub_rs : Ioc (R - s) (R + s) ⊆ Ioi (0 : ℝ) := fun ρ hρ => by
      change 0 < ρ; linarith [hρ.1]
    rw [setLIntegral_congr_fun measurableSet_Ioi hfn,
      lintegral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left hsub_rs]
    have hcont : Continuous (fun r : ℝ => 4 * π * r * √(s ^ 2 - (r - R) ^ 2)) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => by
        change 0 ≤ 4 * π * r * √(s ^ 2 - (r - R) ^ 2)
        have hr0 : 0 < r := by linarith [hr.1]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) pi_pos.le) hr0.le) (sqrt_nonneg _))),
      ← intervalIntegral.integral_of_le (by linarith : R - s ≤ R + s)]
    have hshift : ∫ r in (R - s)..(R + s), 4 * π * r * √(s ^ 2 - (r - R) ^ 2) =
        ∫ v in (-s)..s, 4 * π * (R + v) * √(s ^ 2 - v ^ 2) := by
      have := intervalIntegral.integral_comp_sub_right
        (fun v => 4 * π * (R + v) * √(s ^ 2 - v ^ 2)) R (a := R - s) (b := R + s)
      rw [show R - s - R = -s by ring, show R + s - R = s by ring] at this
      rw [← this]
      exact intervalIntegral.integral_congr (fun r _ => by ring_nf)
    have hsplit : ∫ v in (-s)..s, 4 * π * (R + v) * √(s ^ 2 - v ^ 2) =
        (4 * π * R) * (∫ v in (-s)..s, √(s ^ 2 - v ^ 2)) +
          (4 * π) * (∫ v in (-s)..s, v * √(s ^ 2 - v ^ 2)) := by
      have hc1 : Continuous (fun v => (4 * π * R) * √(s ^ 2 - v ^ 2)) := by fun_prop
      have hc2 : Continuous (fun v => (4 * π) * (v * √(s ^ 2 - v ^ 2))) := by fun_prop
      rw [show (fun v => 4 * π * (R + v) * √(s ^ 2 - v ^ 2)) =
        (fun v => (4 * π * R) * √(s ^ 2 - v ^ 2) + (4 * π) * (v * √(s ^ 2 - v ^ 2))) from
          funext (fun v => by ring),
        intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hodd : ∫ v in (-s)..s, v * √(s ^ 2 - v ^ 2) = 0 := by
      have := intervalIntegral.integral_comp_neg (fun v => v * √(s ^ 2 - v ^ 2)) (a := -s) (b := s)
      simp only [neg_neg, neg_sq, neg_mul] at this
      rw [intervalIntegral.integral_neg] at this
      linarith
    have hsemi : ∫ v in (-s)..s, √(s ^ 2 - v ^ 2) = π * s ^ 2 / 2 := by
      have hsub := intervalIntegral.integral_deriv_smul_comp (a := -(π / 2)) (b := π / 2)
        (f := fun θ => s * sin θ) (f' := fun θ => s * cos θ)
        (g := fun v => √(s ^ 2 - v ^ 2))
        (fun θ _ => by simpa using (hasDerivAt_sin θ).const_mul s)
        (by fun_prop) (by fun_prop)
      have hcg : ∫ θ in (-(π / 2))..(π / 2), s * cos θ * √(s ^ 2 - (s * sin θ) ^ 2) =
          ∫ θ in (-(π / 2))..(π / 2), s ^ 2 * ((1 + cos (2 * θ)) / 2) := by
        refine intervalIntegral.integral_congr (fun θ hθ => ?_)
        rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
        have hc_nn : 0 ≤ cos θ := cos_nonneg_of_mem_Icc hθ
        have hsq : s ^ 2 - (s * sin θ) ^ 2 = (s * cos θ) ^ 2 := by
          have := cos_sq_add_sin_sq θ; nlinarith
        have h2c : cos θ ^ 2 = (1 + cos (2 * θ)) / 2 := by rw [cos_two_mul]; ring
        rw [hsq, sqrt_sq (mul_nonneg hs.le hc_nn)]
        calc s * cos θ * (s * cos θ) = s ^ 2 * cos θ ^ 2 := by ring
          _ = s ^ 2 * ((1 + cos (2 * θ)) / 2) := by rw [h2c]
      simp only [sin_neg, sin_pi_div_two, mul_one, mul_neg, smul_eq_mul, Function.comp_apply] at hsub
      rw [← hsub, hcg]
      let F : ℝ → ℝ := fun θ => s ^ 2 * (θ / 2 + sin (2 * θ) / 4)
      have hF : ∀ θ ∈ Set.uIcc (-(π / 2)) (π / 2),
          HasDerivAt F (s ^ 2 * ((1 + cos (2 * θ)) / 2)) θ := by
        intro θ _
        have h2 : HasDerivAt (fun u => sin (2 * u)) (2 * cos (2 * θ)) θ := by
          exact ((Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).congr_deriv (by ring)
        refine ((((hasDerivAt_id θ).div_const 2).add (h2.div_const 4)).const_mul (s ^ 2)).congr_deriv
          (by ring)
      have hci : Continuous (fun θ => s ^ 2 * ((1 + cos (2 * θ)) / 2)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hci.intervalIntegrable _ _)]
      simp only [F, show 2 * (π / 2) = π by ring, show 2 * -(π / 2) = -π by ring,
        sin_pi, sin_neg]
      ring
    rw [hshift, hsplit, hodd, hsemi, max_eq_right hU.le, ← hs2]
    ring

lemma volume_torus_annulus (R c a : ℝ) (hR : 0 < R) (haR : a < R ^ 2) (hca : c ≤ a) :
    volume {p : (ℝ × ℝ) × ℝ |
        c < (√(p.1.1 ^ 2 + p.1.2 ^ 2) - R) ^ 2 + p.2 ^ 2 ∧
        (√(p.1.1 ^ 2 + p.1.2 ^ 2) - R) ^ 2 + p.2 ^ 2 < a} =
      ENNReal.ofReal (2 * π ^ 2 * R * (max 0 a - max 0 c)) := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun p => (√(p.1.1 ^ 2 + p.1.2 ^ 2) - R) ^ 2 + p.2 ^ 2
  have hf : Continuous f := by fun_prop
  let Sa : Set ((ℝ × ℝ) × ℝ) := {p | f p < a}
  let Sc : Set ((ℝ × ℝ) × ℝ) := {p | f p ≤ c}
  let Sc' : Set ((ℝ × ℝ) × ℝ) := {p | f p < c}
  -- Compute `volume Sc = ENNReal.ofReal (2 * π ^ 2 * R * max 0 c)` by monotone intersection of `{f p < c + 1/(n+1)}`
  rcases eq_or_lt_of_le hca with rfl | hlt
  · have hemp : {p : (ℝ × ℝ) × ℝ | c < f p ∧ f p < c} = ∅ := by
      ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; intro h; linarith
    change volume {p | c < f p ∧ f p < c} = _
    simp [hemp]
  · have hSc_eq : volume Sc = ENNReal.ofReal (2 * π ^ 2 * R * max 0 c) := by
      let δ := (a - c) / 2
      have hδ : 0 < δ := by simp [δ]; linarith
      let T : ℕ → Set ((ℝ × ℝ) × ℝ) := fun n => {p | f p < c + δ / ((n : ℝ) + 1)}
      have hanti : Antitone T := fun m n hmn p (hp : f p < _) =>
        lt_of_lt_of_le hp (add_le_add_right
          (div_le_div_of_nonneg_left hδ.le (by positivity)
            (add_le_add_left (Nat.cast_le.2 hmn) 1)) c)
      have hmeas : ∀ n, MeasurableSet (T n) :=
        fun n => (isOpen_lt hf continuous_const).measurableSet
      have hTvol : ∀ n, volume (T n) =
          ENNReal.ofReal (2 * π ^ 2 * R * max 0 (c + δ / ((n : ℝ) + 1))) := by
        intro n
        have hle : δ / ((n : ℝ) + 1) ≤ δ :=
          div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact volume_torus_slice R _ hR (by simp only [δ] at hle; linarith)
      have hfin : volume (T 0) ≠ ⊤ := by rw [hTvol 0]; exact ENNReal.ofReal_ne_top
      have ht_lim : Tendsto (fun n : ℕ => c + δ / ((n : ℝ) + 1)) atTop (𝓝 c) := by
        have h0 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        simpa using (tendsto_const_nhds (x := c)).add h0
      have hiInter : (⋂ n, T n) = Sc := by
        ext p; simp only [mem_iInter, T, Sc, mem_ofPred_eq]
        exact ⟨fun hall => le_of_tendsto_of_tendsto tendsto_const_nhds ht_lim
            (Filter.Eventually.of_forall fun n => (hall n).le),
          fun hpc n => lt_of_le_of_lt hpc (lt_add_of_pos_right c (div_pos hδ (by positivity)))⟩
      have htend1 : Tendsto (fun n => volume (T n)) atTop (𝓝 (volume Sc)) := by
        rw [← hiInter]; exact tendsto_measure_iInter_atTop (fun n => (hmeas n).nullMeasurableSet)
          hanti ⟨0, hfin⟩
      have htend2 : Tendsto (fun n => volume (T n)) atTop
          (𝓝 (ENNReal.ofReal (2 * π ^ 2 * R * max 0 c))) := by
        simp_rw [hTvol]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul
            ((continuous_const.max continuous_id).continuousAt.tendsto.comp ht_lim))
      exact tendsto_nhds_unique htend1 htend2
    have hdiff : {p : (ℝ × ℝ) × ℝ | c < f p ∧ f p < a} = Sa \ Sc := by
      ext p; simp [Sa, Sc, not_le, and_comm]
    change volume {p | c < f p ∧ f p < a} = _
    have hsub_ca : Sc ⊆ Sa := fun p (hp : f p ≤ c) => lt_of_le_of_lt hp hlt
    have hSc_m : NullMeasurableSet Sc volume := (isClosed_le hf continuous_const).nullMeasurableSet
    have hSc_f : volume Sc ≠ ⊤ := by rw [hSc_eq]; exact ENNReal.ofReal_ne_top
    rw [hdiff, measure_sdiff hsub_ca hSc_m hSc_f, volume_torus_slice R a hR haR, hSc_eq,
      ← ENNReal.ofReal_sub _ (mul_nonneg (by positivity) (le_max_left 0 c))]
    congr 1; ring

lemma tubeVolume_M2 (R2 r : ℝ) (hR2 : 10 < R2) (hr : r ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    tubeVolume (M2 R2) r =
      16 / 3 * π ^ 2 * R2 * ((2 + r) ^ 3 - (2 - r) ^ 3) -
        if 1 < r then π ^ 2 * R2 * (12 * (r - 1) ^ 2 + 8 / 3 * (r - 1) ^ 3) else 0 := by
  set a := 2 + r
  set c := 2 - r
  have hr1 : 1 / 2 < r := hr.1
  have hr2 : r < 3 / 2 := hr.2
  have ha_pos : 0 < a := by simp [a]; linarith
  have hc_pos : 0 < c := by simp [c]; linarith
  have hca : c < a := by simp [a, c]; linarith
  have haR : a ^ 2 < R2 ^ 2 := sq_lt_sq' (by simp [a]; linarith) (by simp [a]; linarith)
  let Q : ℝ → ℝ × (ℝ × ℝ) × ℝ → ℝ := fun c0 q =>
    (q.1 - c0) ^ 2 + (√(q.2.1.1 ^ 2 + q.2.1.2 ^ 2) - R2) ^ 2 + q.2.2 ^ 2
  have hQc : ∀ c0, Continuous (Q c0) := fun c0 => by fun_prop
  let S : Set (ℝ × (ℝ × ℝ) × ℝ) :=
    {q | (c ^ 2 < Q (-3) q ∧ Q (-3) q < a ^ 2) ∨ (c ^ 2 < Q 3 q ∧ Q 3 q < a ^ 2)}
  have hS : MeasurableSet S :=
    (((isOpen_lt continuous_const (hQc (-3))).inter (isOpen_lt (hQc (-3)) continuous_const)).union
      ((isOpen_lt continuous_const (hQc 3)).inter (isOpen_lt (hQc 3) continuous_const))).measurableSet
  have hsq_iff : ∀ u : ℝ, 0 ≤ u → (|√u - 2| < r ↔ c ^ 2 < u ∧ u < a ^ 2) := by
    intro u hu
    rw [abs_lt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by calc c ^ 2 < (√u) ^ 2 := sq_lt_sq' (by simp [c]; linarith) (by simp [c]; linarith)
                  _ = u := sq_sqrt hu,
             by calc u = (√u) ^ 2 := (sq_sqrt hu).symm
                  _ < a ^ 2 := sq_lt_sq' (by linarith [sqrt_nonneg u]) (by simp [a]; linarith)⟩
    · rintro ⟨h1, h2⟩
      have h1' : c < √u := by rw [← sqrt_sq hc_pos.le]; exact sqrt_lt_sqrt (sq_nonneg _) h1
      have h2' : √u < a := by rw [← sqrt_sq ha_pos.le]; exact sqrt_lt_sqrt hu h2
      exact ⟨by simp [c] at h1'; linarith, by simp [a] at h2'; linarith⟩
  have hpre : tubeNeighborhood (M2 R2) r = euc4To121 ⁻¹' S := by
    ext x
    have hunion : infDist x (M2 R2) < r ↔
        infDist x (M2Single (-3) R2) < r ∨ infDist x (M2Single 3 R2) < r := by
      rw [M2, infDist_lt_iff ((isConnected_M2Single (-3) R2 (by linarith)).nonempty.mono subset_union_left),
        infDist_lt_iff (isConnected_M2Single (-3) R2 (by linarith)).nonempty,
        infDist_lt_iff (isConnected_M2Single 3 R2 (by linarith)).nonempty]
      exact ⟨fun ⟨y, hy, hd⟩ => hy.elim (fun h => Or.inl ⟨y, h, hd⟩) (fun h => Or.inr ⟨y, h, hd⟩),
        fun h => h.elim (fun ⟨y, hy, hd⟩ => ⟨y, Or.inl hy, hd⟩) (fun ⟨y, hy, hd⟩ => ⟨y, Or.inr hy, hd⟩)⟩
    change infDist x (M2 R2) < r ↔ euc4To121 x ∈ S
    rw [hunion, infDist_M2Single (-3) R2 (by linarith), infDist_M2Single 3 R2 (by linarith),
      hsq_iff _ (by positivity), hsq_iff _ (by positivity)]
    rfl
  -- For any `x₀ ∈ ℝ`, the slice `Prod.mk x₀ ⁻¹' S` is the single concentric annulus around `sign(x₀) * 3`!
  have hslice : ∀ x0 : ℝ, volume (Prod.mk x0 ⁻¹' S) =
      ENNReal.ofReal (2 * π ^ 2 * R2 *
        (max 0 (a ^ 2 - (|x0| - 3) ^ 2) - max 0 (c ^ 2 - (|x0| - 3) ^ 2))) := by
    intro x0
    have hset : Prod.mk x0 ⁻¹' S =
        {p : (ℝ × ℝ) × ℝ |
          c ^ 2 - (|x0| - 3) ^ 2 < (√(p.1.1 ^ 2 + p.1.2 ^ 2) - R2) ^ 2 + p.2 ^ 2 ∧
          (√(p.1.1 ^ 2 + p.1.2 ^ 2) - R2) ^ 2 + p.2 ^ 2 < a ^ 2 - (|x0| - 3) ^ 2} := by
      ext p
      set V := (√(p.1.1 ^ 2 + p.1.2 ^ 2) - R2) ^ 2 + p.2 ^ 2
      have hV : 0 ≤ V := by positivity
      simp only [mem_preimage, S, Q, mem_ofPred_eq]
      rcases le_total 0 x0 with hx0 | hx0
      · rw [abs_of_nonneg hx0]
        constructor
        · rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
          · -- `V < a^2 - (x0 + 3)^2 ≤ a^2 - (x0 - 3)^2` and `(x0 - 3)^2 > c^2`
            have ha_le : a < 7 / 2 := by simp [a]; linarith
            have hx0_lt : x0 < 1 / 2 := by nlinarith
            have hc_lt : c ^ 2 < (x0 - 3) ^ 2 := by
              have : c < 3 / 2 := by simp [c]; linarith
              nlinarith
            exact ⟨by linarith, by nlinarith⟩
          · exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩; exact Or.inr ⟨by linarith, by linarith⟩
      · rw [abs_of_nonpos hx0]
        have hsq_eq : (-x0 - 3) ^ 2 = (x0 - -3) ^ 2 := by ring
        rw [hsq_eq]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
          · exact ⟨by linarith, by linarith⟩
          · have ha_le : a < 7 / 2 := by simp [a]; linarith
            have hx0_gt : -1 / 2 < x0 := by nlinarith
            have hc_lt : c ^ 2 < (x0 + 3) ^ 2 := by
              have : c < 3 / 2 := by simp [c]; linarith
              nlinarith
            exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨h1, h2⟩; exact Or.inl ⟨by linarith, by linarith⟩
    rw [hset, volume_torus_annulus R2 _ _ (by linarith)
      (by nlinarith [sq_nonneg (|x0| - 3)]) (by nlinarith)]
  -- Helper: `∫ x0 : ℝ, max 0 (d^2 - (|x0| - 3)^2) = 8/3 * d^3 - if 3 < d then 2*(3*(d-3)^2 + 2/3*(d-3)^3) else 0`
  have hint_cap : ∀ d : ℝ, 0 < d →
      Integrable (fun x0 : ℝ => max 0 (d ^ 2 - (|x0| - 3) ^ 2)) ∧
      ∫ x0 : ℝ, max 0 (d ^ 2 - (|x0| - 3) ^ 2) =
        8 / 3 * d ^ 3 - if 3 < d then 2 * (3 * (d - 3) ^ 2 + 2 / 3 * (d - 3) ^ 3) else 0 := by
    intro d hd
    let h : ℝ → ℝ := fun x0 => max 0 (d ^ 2 - (|x0| - 3) ^ 2)
    have hcont : Continuous h := by fun_prop
    have hsupp : ∀ x0, x0 ∉ Icc (-(3 + d)) (3 + d) → h x0 = 0 := by
      intro x0 hx0
      have hgt : 3 + d < |x0| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx0
        rcases hx0 with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact max_eq_left (by nlinarith)
    have hint : Integrable h := by
      have hi : IntegrableOn h (Icc (-(3 + d)) (3 + d)) := hcont.integrableOn_Icc
      rw [← integrable_indicator_iff measurableSet_Icc] at hi
      refine hi.congr (Filter.Eventually.of_forall fun x0 => ?_)
      by_cases hm : x0 ∈ Icc (-(3 + d)) (3 + d)
      · exact indicator_of_mem hm h
      · rw [indicator_of_notMem hm, hsupp x0 hm]
    refine ⟨hint, ?_⟩
    have hrestrict : ∫ x0, h x0 = ∫ x0 in (-(3 + d))..(3 + d), h x0 := by
      rw [intervalIntegral.integral_of_le (by linarith),
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne : ({-(3 + d)} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.2 (by simp)
      filter_upwards [hne] with x0 hx0
      by_cases hm : x0 ∈ Ioc (-(3 + d)) (3 + d)
      · exact (indicator_of_mem hm h).symm
      · have hm' : x0 ∉ Icc (-(3 + d)) (3 + d) := fun hc =>
          hm ⟨lt_of_le_of_ne hc.1 (Ne.symm hx0), hc.2⟩
        rw [indicator_of_notMem hm, hsupp x0 hm']
    have heven : ∫ x0 in (-(3 + d))..(3 + d), h x0 = 2 * ∫ x0 in (0 : ℝ)..(3 + d), h x0 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (b := 0) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
      have hneg := intervalIntegral.integral_comp_neg h (a := 0) (b := 3 + d)
      simp only [h, abs_neg, neg_zero] at hneg
      simp only [h]; linarith
    rw [hrestrict, heven]
    have hpos_eq : ∫ x0 in (0 : ℝ)..(3 + d), h x0 =
        ∫ x0 in (max 0 (3 - d))..(3 + d), (d ^ 2 - (x0 - 3) ^ 2) := by
      have hlo : 0 ≤ max 0 (3 - d) := le_max_left 0 _
      have hhi : max 0 (3 - d) ≤ 3 + d := max_le (by linarith) (by linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := max 0 (3 - d))
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
      have hz : ∫ x0 in (0 : ℝ)..(max 0 (3 - d)), h x0 = 0 := by
        rw [intervalIntegral.integral_of_le hlo]
        refine setIntegral_eq_zero_of_forall_eq_zero (fun x0 hx0 => ?_)
        have h1 : 0 < x0 := hx0.1
        have h2 : x0 ≤ 3 - d := by
          rcases le_total 0 (3 - d) with ht | ht
          · rw [max_eq_right ht] at hx0; exact hx0.2
          · exfalso; rw [max_eq_left ht] at hx0; linarith [hx0.2]
        simp only [h, abs_of_pos h1]
        exact max_eq_left (by nlinarith)
      rw [hz, zero_add]
      refine intervalIntegral.integral_congr (fun x0 hx0 => ?_)
      rw [Set.uIcc_of_le hhi] at hx0
      have hx0_nn : 0 ≤ x0 := le_trans hlo hx0.1
      have hx0_ge : 3 - d ≤ x0 := le_trans (le_max_right 0 _) hx0.1
      simp only [h, abs_of_nonneg hx0_nn]
      exact max_eq_right (by nlinarith [hx0.2])
    rw [hpos_eq]
    have hprim : ∀ p q : ℝ, ∫ x0 in p..q, (d ^ 2 - (x0 - 3) ^ 2) =
        (d ^ 2 * (q - 3) - (q - 3) ^ 3 / 3) - (d ^ 2 * (p - 3) - (p - 3) ^ 3 / 3) := by
      intro p q
      let F : ℝ → ℝ := fun x0 => d ^ 2 * (x0 - 3) - (x0 - 3) ^ 3 / 3
      have hcp : Continuous (fun x0 : ℝ => d ^ 2 - (x0 - 3) ^ 2) := by fun_prop
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x0 _ => ?_)
        (hcp.intervalIntegrable _ _)
      have hs : HasDerivAt (fun t => t - 3) 1 x0 := (hasDerivAt_id x0).sub_const 3
      refine ((hs.const_mul (d ^ 2)).sub ((hs.pow 3).div_const 3)).congr_deriv ?_
      norm_num
    rw [hprim]
    by_cases h3d : 3 < d
    · rw [if_pos h3d, max_eq_left (by linarith)]; ring
    · rw [if_neg h3d, max_eq_right (by linarith)]; ring
  let g : ℝ → ℝ := fun x0 =>
    2 * π ^ 2 * R2 * (max 0 (a ^ 2 - (|x0| - 3) ^ 2) - max 0 (c ^ 2 - (|x0| - 3) ^ 2))
  have hgnn : ∀ x0, 0 ≤ g x0 := fun x0 =>
    mul_nonneg (by positivity) (sub_nonneg.2 (max_le_max_left 0 (by nlinarith)))
  have hg_int : Integrable g :=
    ((hint_cap a ha_pos).1.sub (hint_cap c hc_pos).1).const_mul (2 * π ^ 2 * R2)
  have hvol : volume (tubeNeighborhood (M2 R2) r) = ENNReal.ofReal (∫ x0, g x0) := by
    rw [hpre, measurePreserving_euc4To121.measure_preimage hS.nullMeasurableSet,
      Measure.volume_eq_prod ℝ ((ℝ × ℝ) × ℝ), Measure.prod_apply hS,
      show (fun x0 => volume (Prod.mk x0 ⁻¹' S)) = (fun x0 => ENNReal.ofReal (g x0)) from
        funext hslice,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hgnn)]
  rw [tubeVolume, Measure.real, hvol, ENNReal.toReal_ofReal (integral_nonneg hgnn),
    show ∫ x0, g x0 = 2 * π ^ 2 * R2 *
      ((∫ x0, max 0 (a ^ 2 - (|x0| - 3) ^ 2)) - ∫ x0, max 0 (c ^ 2 - (|x0| - 3) ^ 2)) by
      simp only [g]; rw [integral_const_mul, integral_sub (hint_cap a ha_pos).1 (hint_cap c hc_pos).1],
    (hint_cap a ha_pos).2, (hint_cap c hc_pos).2,
    if_neg (show ¬ 3 < c by simp [c]; linarith)]
  have haiff : 3 < a ↔ 1 < r := by simp [a]; constructor <;> intro h <;> linarith
  have hasub : a - 3 = r - 1 := by simp [a]; ring
  by_cases h1r : 1 < r
  · rw [if_pos (haiff.2 h1r), if_pos h1r, hasub]; ring
  · rw [if_neg (fun h => h1r (haiff.1 h)), if_neg h1r]; ring

/-! ### Section 5: Smooth profile curve `(α, β)` and 2-holed pancake `Σ₂ ⊂ ℝ³` -/

lemma smoothTransition_symm (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  simp only [Real.smoothTransition, sub_sub_cancel]
  have hd : 0 < expNegInvGlue x + expNegInvGlue (1 - x) := Real.smoothTransition.pos_denom x
  have hd' : expNegInvGlue (1 - x) + expNegInvGlue x ≠ 0 := by linarith
  rw [eq_sub_iff_add_eq, add_comm (expNegInvGlue x) (expNegInvGlue (1 - x)), ← add_div, div_eq_one_iff_eq hd']

lemma deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

/-- Upper bound constant `K_st ≥ 1` for `deriv Real.smoothTransition` on all of `ℝ`. -/
noncomputable def Kst : ℝ :=
  max 1 (Classical.choose
    (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
      ((Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)).continuousOn))

lemma one_le_Kst : 1 ≤ Kst := le_max_left 1 _

lemma deriv_smoothTransition_le (x : ℝ) : deriv Real.smoothTransition x ≤ Kst := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have hspec := Classical.choose_spec
      (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
        ((Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)).continuousOn)
    have h1 : deriv Real.smoothTransition x ≤ ‖deriv Real.smoothTransition x‖ :=
      le_abs_self _
    exact h1.trans ((hspec x hx).trans (le_max_right 1 _))
  · simp only [mem_Icc, not_and_or, not_le] at hx
    have hzero : deriv Real.smoothTransition x = 0 := by
      rcases hx with hlt | hgt
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [gt_mem_nhds hlt] with y hy
          exact Real.smoothTransition.zero_of_nonpos hy.le
        rw [hev.deriv_eq, deriv_const]
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [lt_mem_nhds hgt] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        rw [hev.deriv_eq, deriv_const]
    rw [hzero]
    linarith [one_le_Kst]

/-- Half-arclength `L0` of the smooth rim profile, chosen so `0 ≤ ψ'(s) ≤ 1 / 16`. -/
noncomputable def L0 : ℝ := 8 * π * Kst

lemma L0_ge : 24 ≤ L0 := by
  have hpi : 3 < π := pi_gt_three
  have hk : 1 ≤ Kst := one_le_Kst
  unfold L0; nlinarith

lemma L0_pos : 0 < L0 := by linarith [L0_ge]

/-- Odd `C^∞` tangent-angle profile `ψ : ℝ → [-π/2, π/2]` with `ψ = -π/2` on `(-∞, -L0]`
and `ψ = π/2` on `[L0, ∞)`. -/
noncomputable def psi (s : ℝ) : ℝ :=
  π / 2 * (2 * Real.smoothTransition ((s + L0) / (2 * L0)) - 1)

lemma contDiff_psi : ContDiff ℝ ∞ psi := by
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => (s + L0) / (2 * L0)) :=
    (contDiff_id.add contDiff_const).div_const (2 * L0)
  have h2 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition ((s + L0) / (2 * L0))) :=
    Real.smoothTransition.contDiff.comp h1
  exact contDiff_const.mul ((contDiff_const.mul h2).sub contDiff_const)

lemma psi_neg (s : ℝ) : psi (-s) = -psi s := by
  have hL : L0 ≠ 0 := L0_pos.ne'
  have harg : (-s + L0) / (2 * L0) = 1 - (s + L0) / (2 * L0) := by
    field_simp [hL]; ring
  simp only [psi, harg, smoothTransition_symm]; ring

@[simp] lemma psi_zero : psi 0 = 0 := by
  have h := psi_neg 0; rw [neg_zero] at h; linarith

lemma psi_of_ge {s : ℝ} (hs : L0 ≤ s) : psi s = π / 2 := by
  have hL : 0 < 2 * L0 := by linarith [L0_pos]
  have h1 : 1 ≤ (s + L0) / (2 * L0) := (one_le_div hL).2 (by linarith)
  rw [psi, Real.smoothTransition.one_of_one_le h1]; ring

lemma psi_of_le {s : ℝ} (hs : s ≤ -L0) : psi s = -(π / 2) := by
  rw [show s = -(-s) by ring, psi_neg, psi_of_ge (by linarith)]

lemma psi_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (-L0) L0) : psi s ∈ Ioo (-(π / 2)) (π / 2) := by
  have hL : 0 < 2 * L0 := by linarith [L0_pos]
  have h0 : 0 < (s + L0) / (2 * L0) := div_pos (by linarith [hs.1]) hL
  have h1 : (s + L0) / (2 * L0) < 1 := (div_lt_one hL).2 (by linarith [hs.2])
  have hp := Real.smoothTransition.pos_of_pos h0
  have hq := Real.smoothTransition.lt_one_of_lt_one h1
  refine ⟨?_, ?_⟩ <;> (unfold psi; nlinarith [pi_pos])

lemma psi_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < psi s := by
  rcases lt_or_ge s L0 with hlt | hge
  · have hL : 0 < 2 * L0 := by linarith [L0_pos]
    have hgt : 1 / 2 < (s + L0) / (2 * L0) := by
      rw [div_lt_div_iff₀ (by norm_num) hL]; linarith
    have hhalf : Real.smoothTransition (1 / 2) = 1 / 2 := by
      have := smoothTransition_symm (1 / 2); norm_num at this; linarith
    -- For `s ∈ (0, L0)`: use `smoothTransition x > 1/2` for `x > 1/2` (from `expNegInvGlue` strict mono)
    have hst : 1 / 2 < Real.smoothTransition ((s + L0) / (2 * L0)) := by
      set x := (s + L0) / (2 * L0)
      have hx1 : x < 1 := (div_lt_one hL).2 (by linarith)
      have hsub : 1 - x < x := by linarith
      have hpos1 : 0 < 1 - x := by linarith
      have hlt_e : expNegInvGlue (1 - x) < expNegInvGlue x := by
        simp only [expNegInvGlue, if_neg (not_le.2 hpos1),
          if_neg (not_le.2 (lt_trans hpos1 hsub))]
        exact exp_lt_exp.2 (neg_lt_neg (inv_strictAnti₀ hpos1 hsub))
      simp only [Real.smoothTransition]
      rw [div_lt_div_iff₀ (by norm_num) (Real.smoothTransition.pos_denom x)]
      linarith
    unfold psi; nlinarith [pi_pos]
  · rw [psi_of_ge hge]; positivity

lemma psi_mem_Icc (s : ℝ) : psi s ∈ Icc (-(π / 2)) (π / 2) := by
  rcases le_or_gt s (-L0) with h1 | h1
  · rw [psi_of_le h1]; exact ⟨le_rfl, by linarith [pi_pos]⟩
  · rcases le_or_gt L0 s with h2 | h2
    · rw [psi_of_ge h2]; exact ⟨by linarith [pi_pos], le_rfl⟩
    · exact Ioo_subset_Icc_self (psi_mem_Ioo ⟨h1, h2⟩)

lemma deriv_psi_bounds (s : ℝ) : 0 ≤ deriv psi s ∧ deriv psi s ≤ 1 / 16 := by
  have hL : 0 < L0 := L0_pos
  have h1 : HasDerivAt (fun t : ℝ => (t + L0) / (2 * L0)) (1 / (2 * L0)) s := by
    simpa using ((hasDerivAt_id s).add_const L0).div_const (2 * L0)
  have h2 : HasDerivAt (fun t : ℝ => Real.smoothTransition ((t + L0) / (2 * L0)))
      (deriv Real.smoothTransition ((s + L0) / (2 * L0)) * (1 / (2 * L0))) s :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp s h1
  have h3 : HasDerivAt psi
      (π / (2 * L0) * deriv Real.smoothTransition ((s + L0) / (2 * L0))) s := by
    refine (((h2.const_mul 2).sub_const 1).const_mul (π / 2)).congr_deriv ?_
    ring
  rw [h3.deriv]
  refine ⟨mul_nonneg (by positivity) (deriv_smoothTransition_nonneg _), ?_⟩
  calc π / (2 * L0) * deriv Real.smoothTransition ((s + L0) / (2 * L0))
      ≤ π / (2 * L0) * Kst := mul_le_mul_of_nonneg_left (deriv_smoothTransition_le _) (by positivity)
    _ = 1 / 16 := by
        have hk : 0 < Kst := by linarith [one_le_Kst]
        unfold L0; field_simp [pi_pos.ne', hk.ne']; ring

/-- Smooth unit-speed profile components `(alphaP, betaP) : ℝ → ℝ × ℝ`. -/
noncomputable def alphaP (s : ℝ) : ℝ := ∫ v in s..L0, sin (psi v)
noncomputable def betaP (s : ℝ) : ℝ := ∫ v in (0 : ℝ)..s, cos (psi v)
noncomputable def H0 : ℝ := betaP L0

lemma hasDerivAt_alphaP (s : ℝ) : HasDerivAt alphaP (-sin (psi s)) s := by
  have hc : Continuous (fun v => sin (psi v)) := continuous_sin.comp contDiff_psi.continuous
  have h : alphaP = fun t => -(∫ v in L0..t, sin (psi v)) :=
    funext fun t => by rw [alphaP, intervalIntegral.integral_symm L0 t]
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt).neg

lemma hasDerivAt_betaP (s : ℝ) : HasDerivAt betaP (cos (psi s)) s := by
  have hc : Continuous (fun v => cos (psi v)) := continuous_cos.comp contDiff_psi.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt

lemma contDiff_of_deriv_smooth {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hs : ContDiff ℝ ∞ f') : ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt)
  | succ m _ =>
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
      rw [show deriv f = f' from funext fun x => (hd x).deriv]
      exact hs.of_le (WithTop.coe_le_coe.2 le_top)

lemma contDiff_alphaP : ContDiff ℝ ∞ alphaP :=
  contDiff_of_deriv_smooth hasDerivAt_alphaP (contDiff_sin.comp contDiff_psi).neg

lemma contDiff_betaP : ContDiff ℝ ∞ betaP :=
  contDiff_of_deriv_smooth hasDerivAt_betaP (contDiff_cos.comp contDiff_psi)

lemma alphaP_even (s : ℝ) : alphaP (-s) = alphaP s := by
  have hodd : ∫ v in (-L0)..L0, sin (psi v) = 0 := by
    have h := intervalIntegral.integral_comp_neg (fun v => sin (psi v)) (a := -L0) (b := L0)
    simp only [neg_neg, psi_neg, sin_neg] at h
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hc : Continuous (fun v => sin (psi v)) := continuous_sin.comp contDiff_psi.continuous
  have h1 := intervalIntegral.integral_comp_neg (fun v => sin (psi v)) (a := -s) (b := -L0)
  simp only [neg_neg, psi_neg, sin_neg] at h1
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm s L0] at h1
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := -s) (b := -L0) (c := L0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  simp only [alphaP]
  linarith

lemma betaP_odd (s : ℝ) : betaP (-s) = -betaP s := by
  have h := intervalIntegral.integral_comp_neg (fun v => cos (psi v)) (a := 0) (b := -s)
  simp only [neg_zero, neg_neg, psi_neg, cos_neg] at h
  simp only [betaP]
  rw [h, intervalIntegral.integral_symm 0 s]

lemma alphaP_of_ge {s : ℝ} (hs : L0 ≤ s) : alphaP s = L0 - s := by
  simp only [alphaP]
  rw [intervalIntegral.integral_symm L0 s,
    intervalIntegral.integral_congr (fun v hv => show sin (psi v) = 1 by
      rw [Set.uIcc_of_le hs] at hv
      rw [psi_of_ge hv.1, sin_pi_div_two]),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

lemma alphaP_of_le {s : ℝ} (hs : s ≤ -L0) : alphaP s = L0 + s := by
  rw [show s = -(-s) by ring, alphaP_even, alphaP_of_ge (by linarith)]; ring

lemma betaP_of_ge {s : ℝ} (hs : L0 ≤ s) : betaP s = H0 := by
  have hc : Continuous (fun v => cos (psi v)) := continuous_cos.comp contDiff_psi.continuous
  simp only [betaP, H0]
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := L0) (c := s)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hz : ∫ v in L0..s, cos (psi v) = 0 := by
    rw [intervalIntegral.integral_congr (fun v hv => show cos (psi v) = 0 by
      rw [Set.uIcc_of_le hs] at hv
      rw [psi_of_ge hv.1, cos_pi_div_two]),
      intervalIntegral.integral_zero]
  linarith

lemma betaP_of_le {s : ℝ} (hs : s ≤ -L0) : betaP s = -H0 := by
  rw [show s = -(-s) by ring, betaP_odd, betaP_of_ge (by linarith)]

lemma alphaP_le_L0 {s : ℝ} (hs : s ∈ Icc (-L0) L0) : alphaP s ≤ L0 := by
  wlog hnn : 0 ≤ s generalizing s
  · rw [← alphaP_even]; exact this ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
  have hc : Continuous (fun v => sin (psi v)) := continuous_sin.comp contDiff_psi.continuous
  calc alphaP s = ∫ v in s..L0, sin (psi v) := rfl
    _ ≤ ∫ _ in s..L0, (1 : ℝ) := intervalIntegral.integral_mono_on hs.2
        (hc.intervalIntegrable _ _) intervalIntegrable_const (fun v _ => sin_le_one _)
    _ = L0 - s := by simp
    _ ≤ L0 := by linarith

lemma alphaP_gt_three_cos {s : ℝ} (hs : s ∈ Ioo (-L0) L0) : 3 * cos (psi s) < alphaP s := by
  wlog hnn : 0 ≤ s generalizing s
  · rw [← alphaP_even, show cos (psi s) = cos (psi (-s)) by rw [psi_neg, cos_neg]]
    exact this ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
  let g : ℝ → ℝ := fun u => alphaP u - 3 * cos (psi u)
  have hgL : g L0 = 0 := by simp [g, alphaP_of_ge le_rfl, psi_of_ge le_rfl]
  have hgd : ∀ u, HasDerivAt g (-sin (psi u) * (1 - 3 * deriv psi u)) u := by
    intro u
    have hpsi : HasDerivAt psi (deriv psi u) u :=
      (contDiff_psi.differentiable (by simp) u).hasDerivAt
    have hc : HasDerivAt (fun t => 3 * cos (psi t)) (3 * (-sin (psi u) * deriv psi u)) u :=
      (hpsi.cos).const_mul 3
    refine ((hasDerivAt_alphaP u).sub hc).congr_deriv (by ring)
  have hneg : ∀ u ∈ Ioo s L0, deriv g u < 0 := by
    intro u hu
    rw [(hgd u).deriv]
    have hu_pos : 0 < u := lt_of_le_of_lt hnn hu.1
    have hsp : 0 < sin (psi u) :=
      sin_pos_of_pos_of_lt_pi (psi_pos_of_pos hu_pos)
        (lt_trans (psi_mem_Ioo ⟨by linarith [L0_pos], hu.2⟩).2 (by linarith [pi_pos]))
    have hdp : 0 < 1 - 3 * deriv psi u := by linarith [(deriv_psi_bounds u).2]
    nlinarith
  have hanti : StrictAntiOn g (Icc s L0) :=
    strictAntiOn_of_deriv_neg (convex_Icc s L0)
      (fun u _ => (hgd u).continuousAt.continuousWithinAt)
      (fun u hu => hneg u (by rwa [interior_Icc] at hu))
  have hlt : g L0 < g s := hanti ⟨le_rfl, hs.2.le⟩ ⟨hs.2.le, le_rfl⟩ hs.2
  rw [hgL] at hlt; simp only [g] at hlt; linarith

lemma alphaP_pos {s : ℝ} (hs : s ∈ Ioo (-L0) L0) : 0 < alphaP s := by
  have hc : 0 < cos (psi s) := cos_pos_of_mem_Ioo (psi_mem_Ioo hs)
  linarith [alphaP_gt_three_cos hs]

lemma cos_psi_nonneg (s : ℝ) : 0 ≤ cos (psi s) :=
  cos_nonneg_of_mem_Icc (by
    have h := psi_mem_Icc s; exact ⟨h.1, h.2⟩)

lemma alphaP_add_t_cos_pos {s t : ℝ} (hs : s ∈ Ioo (-L0) L0) (ht : |t| ≤ 3) :
    0 < alphaP s + t * cos (psi s) := by
  have h1 := alphaP_gt_three_cos hs
  have h2 := cos_psi_nonneg s
  have h3 := (abs_le.1 ht).1
  nlinarith

lemma betaP_mono : Monotone betaP :=
  monotone_of_deriv_nonneg (fun s => (hasDerivAt_betaP s).differentiableAt)
    (fun s => by rw [(hasDerivAt_betaP s).deriv]; exact cos_psi_nonneg s)

lemma betaP_strictMono : StrictMonoOn betaP (Icc (-L0) L0) :=
  strictMonoOn_of_deriv_pos (convex_Icc (-L0) L0) contDiff_betaP.continuous.continuousOn
    (fun s hs => by
      rw [interior_Icc] at hs
      rw [(hasDerivAt_betaP s).deriv]
      exact cos_pos_of_mem_Ioo (psi_mem_Ioo hs))

lemma H0_gt : 8 ≤ H0 := by
  have h16 : (16 : ℝ) ≤ L0 := by linarith [L0_ge]
  have hpsi_le : ∀ v ∈ Icc (0 : ℝ) 16, psi v ≤ π / 3 := by
    intro v hv
    have hanti : Monotone (fun t : ℝ => (1 / 16 : ℝ) * t - psi t) :=
      monotone_of_deriv_nonneg
        (fun t => ((hasDerivAt_id t).const_mul (1 / 16)).differentiableAt.sub
          (contDiff_psi.differentiable (by simp) t))
        (fun t => by
          have hd : HasDerivAt (fun u : ℝ => (1 / 16 : ℝ) * u - psi u)
              (1 / 16 - deriv psi t) t :=
            (((hasDerivAt_id t).const_mul (1 / 16)).sub
              (contDiff_psi.differentiable (by simp) t).hasDerivAt).congr_deriv (by ring)
          rw [hd.deriv]; linarith [(deriv_psi_bounds t).2])
    have hm := hanti hv.1
    simp only [mul_zero, psi_zero, sub_zero] at hm
    linarith [hv.2, pi_gt_three]
  have hcos_ge : ∀ v ∈ Icc (0 : ℝ) 16, (1 / 2 : ℝ) ≤ cos (psi v) := by
    intro v hv
    have hnn : 0 ≤ psi v := by
      rcases eq_or_lt_of_le hv.1 with rfl | hp
      · simp
      · exact (psi_pos_of_pos hp).le
    calc (1 / 2 : ℝ) = cos (π / 3) := cos_pi_div_three.symm
      _ ≤ cos (psi v) := cos_le_cos_of_nonneg_of_le_pi hnn (by linarith [pi_pos]) (hpsi_le v hv)
  have h16_le : betaP 16 ≤ H0 := betaP_mono h16
  have hcc : Continuous (fun v => cos (psi v)) := continuous_cos.comp contDiff_psi.continuous
  have hge : (8 : ℝ) ≤ betaP 16 := by
    calc (8 : ℝ) = ∫ _ in (0 : ℝ)..16, (1 / 2 : ℝ) := by norm_num
      _ ≤ ∫ v in (0 : ℝ)..16, cos (psi v) :=
          intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            (hcc.intervalIntegrable _ _) hcos_ge
      _ = betaP 16 := rfl
  linarith

/-- The 1-line Gauss-Bonnet/FTC integral `∫ s in (-L0)..L0, deriv psi s * cos (psi s) = 2`. -/
lemma integral_deriv_psi_mul_cos :
    ∫ s in (-L0)..L0, deriv psi s * cos (psi s) = 2 := by
  have hd : ∀ s ∈ Set.uIcc (-L0) L0,
      HasDerivAt (fun t => sin (psi t)) (deriv psi s * cos (psi s)) s := by
    intro s _
    have hp : HasDerivAt psi (deriv psi s) s :=
      (contDiff_psi.differentiable (by simp) s).hasDerivAt
    exact hp.sin.congr_deriv (by ring)
  have hc : Continuous (fun s => deriv psi s * cos (psi s)) :=
    (contDiff_psi.continuous_deriv (by simp)).mul (continuous_cos.comp contDiff_psi.continuous)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),
    psi_of_ge le_rfl, psi_of_le le_rfl, sin_pi_div_two, sin_neg, sin_pi_div_two]
  norm_num

/-! #### Normal collar map `profOut (s, t) = (α s + t cos ψ s, β s + t sin ψ s)` -/

noncomputable def profOut (p : ℝ × ℝ) : ℝ × ℝ :=
  (alphaP p.1 + p.2 * cos (psi p.1), betaP p.1 + p.2 * sin (psi p.1))

lemma contDiff_profOut : ContDiff ℝ ∞ profOut := by
  unfold profOut
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => psi p.1) := contDiff_psi.comp contDiff_fst
  exact ((contDiff_alphaP.comp contDiff_fst).add (contDiff_snd.mul (contDiff_cos.comp h1))).prodMk
    ((contDiff_betaP.comp contDiff_fst).add (contDiff_snd.mul (contDiff_sin.comp h1)))

/-- Euclidean 2D squared distance on `ℝ × ℝ`. -/
def sqDist2 (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

lemma sqDist2_profOut_self (s t : ℝ) : sqDist2 (profOut (s, t)) (alphaP s, betaP s) = t ^ 2 := by
  simp only [sqDist2, profOut, add_sub_cancel_left]
  calc (t * cos (psi s)) ^ 2 + (t * sin (psi s)) ^ 2
      = t ^ 2 * (cos (psi s) ^ 2 + sin (psi s) ^ 2) := by ring
    _ = t ^ 2 := by rw [cos_sq_add_sin_sq, mul_one]

/-- CRITICAL GLOBAL REACH LEMMA: For EVERY `s, s' ∈ ℝ` and `|t| < 3`,
`t^2 ≤ sqDist2 (profOut (s, t)) (alphaP s', betaP s')`, with STRICT inequality whenever `s' ≠ s`! -/
lemma sqDist2_profOut_ge {s s' t : ℝ} (ht : |t| < 3) :
    t ^ 2 ≤ sqDist2 (profOut (s, t)) (alphaP s', betaP s') ∧
      (sqDist2 (profOut (s, t)) (alphaP s', betaP s') = t ^ 2 → s' = s) := by
  -- Set `p = profOut (s, t)` and minimize `f(u) = sqDist2 p (alphaP u, betaP u)`!
  -- Wait: prove global uniqueness directly:
  -- 1) First show `f(u) → +∞` as `|u| → ∞` (since for `u ≥ L0`, `alphaP u = L0 - u → -∞`; for `u ≤ -L0`, `alphaP u = L0 + u → -∞`),
  --    so `f` attains its global minimum at some `u₀ ∈ ℝ`!
  -- 2) At ANY global minimizer `u₀`, `f'(u₀) = 0`, which says `(p - γ(u₀)) ⟂ γ'(u₀)`,
  --    hence `p = γ(u₀) + t₀ * (cos (psi u₀), sin (psi u₀)) = profOut (u₀, t₀)` with `t₀^2 = f(u₀) ≤ f(s) = t^2 < 9`, so `|t₀| ≤ |t| < 3`!
  -- 3) Now we ONLY need `profOut` IS INJECTIVE ON `ℝ × Ioo (-3) 3`!!
  --    PROVE `profOut (s₁, t₁) = profOut (s₂, t₂)` (`|t₁|, |t₂| < 3`) `⟹ s₁ = s₂ ∧ t₁ = t₂` IN 15 LINES!!
  suffices hinj : ∀ s₁ t₁ s₂ t₂ : ℝ, |t₁| < 3 → |t₂| < 3 →
      profOut (s₁, t₁) = profOut (s₂, t₂) → s₁ = s₂ by
    set p := profOut (s, t)
    let f : ℝ → ℝ := fun u => sqDist2 p (alphaP u, betaP u)
    have hfc : Continuous f := by
      unfold f sqDist2
      exact ((continuous_const.sub contDiff_alphaP.continuous).pow 2).add
        ((continuous_const.sub contDiff_betaP.continuous).pow 2)
    have hfs : f s = t ^ 2 := sqDist2_profOut_self s t
    -- Coercivity: pick `M = max L0 (L0 - p.1 + 4) + |s|`; for `|u| ≥ M`, `f u > 9 > t^2`!
    set M := L0 + |p.1| + |s| + 4
    have hM_pos : 0 < M := by linarith [L0_pos, abs_nonneg p.1, abs_nonneg s]
    obtain ⟨u₀, _, hu₀_min⟩ := (isCompact_Icc (a := -M) (b := M)).exists_isMinOn
      ⟨0, by linarith, by linarith⟩ hfc.continuousOn
    have hs_in : s ∈ Icc (-M) M := by
      have := neg_abs_le s; have := le_abs_self s
      exact ⟨by simp only [M]; linarith [L0_pos, abs_nonneg p.1],
        by simp only [M]; linarith [L0_pos, abs_nonneg p.1]⟩
    have hglob : ∀ u : ℝ, f u₀ ≤ f u := by
      intro u
      by_cases hu : u ∈ Icc (-M) M
      · exact hu₀_min hu
      · have hfu : 9 < f u := by
          simp only [mem_Icc, not_and_or, not_le] at hu
          rcases hu with hlt | hgt
          · have hal : alphaP u = L0 + u := alphaP_of_le (by linarith [abs_nonneg p.1, abs_nonneg s])
            have hdiff : p.1 - alphaP u > 3 := by
              rw [hal]; linarith [neg_abs_le p.1, abs_nonneg s]
            unfold f sqDist2; nlinarith [sq_nonneg (p.2 - betaP u)]
          · have hal : alphaP u = L0 - u := alphaP_of_ge (by linarith [abs_nonneg p.1, abs_nonneg s])
            have hdiff : p.1 - alphaP u > 3 := by
              rw [hal]; linarith [neg_abs_le p.1, abs_nonneg s]
            unfold f sqDist2; nlinarith [sq_nonneg (p.2 - betaP u)]
        have hle : f u₀ ≤ t ^ 2 := hfs ▸ hu₀_min hs_in
        have ht2 : t ^ 2 < 9 := by nlinarith [abs_lt.1 ht]
        linarith
    -- Any global minimizer `v` with `f v ≤ t^2` satisfies `v = s`!
    have hmin_eq : ∀ v : ℝ, (∀ u, f v ≤ f u) → f v ≤ t ^ 2 → v = s := by
      intro v hv hvt
      have hfd : HasDerivAt f
          (2 * (p.1 - alphaP v) * sin (psi v) - 2 * (p.2 - betaP v) * cos (psi v)) v := by
        have h1 := ((hasDerivAt_alphaP v).const_sub p.1).pow 2
        have h2 := ((hasDerivAt_betaP v).const_sub p.2).pow 2
        refine (h1.add h2).congr_deriv (by norm_num; ring)
      have hcrit : deriv f v = 0 := IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall hv)
      rw [hfd.deriv] at hcrit
      set t₀ := (p.1 - alphaP v) * cos (psi v) + (p.2 - betaP v) * sin (psi v)
      have hdx : p.1 - alphaP v = t₀ * cos (psi v) := by
        have hcs := cos_sq_add_sin_sq (psi v)
        calc p.1 - alphaP v
            = (p.1 - alphaP v) * (cos (psi v) ^ 2 + sin (psi v) ^ 2) := by rw [hcs, mul_one]
          _ = t₀ * cos (psi v) +
              sin (psi v) * ((p.1 - alphaP v) * sin (psi v) - (p.2 - betaP v) * cos (psi v)) := by
              simp only [t₀]; ring
          _ = t₀ * cos (psi v) := by
              rw [show (p.1 - alphaP v) * sin (psi v) - (p.2 - betaP v) * cos (psi v) = 0 by
                linarith, mul_zero, add_zero]
      have hdy : p.2 - betaP v = t₀ * sin (psi v) := by
        have hcs := cos_sq_add_sin_sq (psi v)
        calc p.2 - betaP v
            = (p.2 - betaP v) * (cos (psi v) ^ 2 + sin (psi v) ^ 2) := by rw [hcs, mul_one]
          _ = t₀ * sin (psi v) -
              cos (psi v) * ((p.1 - alphaP v) * sin (psi v) - (p.2 - betaP v) * cos (psi v)) := by
              simp only [t₀]; ring
          _ = t₀ * sin (psi v) := by
              rw [show (p.1 - alphaP v) * sin (psi v) - (p.2 - betaP v) * cos (psi v) = 0 by
                linarith, mul_zero, sub_zero]
      have hpv : profOut (v, t₀) = p := by
        ext <;> simp only [profOut] <;> linarith
      have ht0_sq : t₀ ^ 2 = f v := by
        dsimp only [f]; rw [← hpv, sqDist2_profOut_self]
      have ht0 : |t₀| < 3 := by
        have ht9 : t ^ 2 < 9 := by have := abs_lt.1 ht; nlinarith
        have : t₀ ^ 2 < 9 := by linarith
        exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
      exact hinj v t₀ s t ht0 ht hpv
    have hu0s : u₀ = s := hmin_eq u₀ hglob (hfs ▸ hu₀_min hs_in)
    subst hu0s
    refine ⟨hfs ▸ hglob s', fun heq => ?_⟩
    exact hmin_eq s' (fun u => by change sqDist2 p (alphaP s', betaP s') ≤ f u; rw [heq, ← hfs]; exact hglob u) heq.le
  -- Prove injectivity of `profOut` on `ℝ × Ioo (-3) 3`!
  intro s₁ t₁ s₂ t₂ ht₁ ht₂ heq
  have hx : alphaP s₁ + t₁ * cos (psi s₁) = alphaP s₂ + t₂ * cos (psi s₂) :=
    congrArg Prod.fst heq
  have hy : betaP s₁ + t₁ * sin (psi s₁) = betaP s₂ + t₂ * sin (psi s₂) :=
    congrArg Prod.snd heq
  -- First separate the 3 regimes `s ≤ -L0`, `s ∈ (-L0, L0)`, `s ≥ L0` using the sign of `x` and `y`!
  have hreg : ∀ s t : ℝ, |t| < 3 →
      (s ∈ Ioo (-L0) L0 → 0 < alphaP s + t * cos (psi s)) ∧
      (L0 ≤ s → alphaP s + t * cos (psi s) ≤ 0 ∧ 0 < betaP s + t * sin (psi s)) ∧
      (s ≤ -L0 → alphaP s + t * cos (psi s) ≤ 0 ∧ betaP s + t * sin (psi s) < 0) := by
    intro s t ht
    refine ⟨fun hs => alphaP_add_t_cos_pos hs ht.le, ?_, ?_⟩
    · intro hs
      rw [alphaP_of_ge hs, betaP_of_ge hs, psi_of_ge hs, cos_pi_div_two, sin_pi_div_two]
      exact ⟨by linarith, by linarith [H0_gt, (abs_lt.1 ht).1]⟩
    · intro hs
      rw [alphaP_of_le hs, betaP_of_le hs, psi_of_le hs, cos_neg, cos_pi_div_two,
        sin_neg, sin_pi_div_two]
      exact ⟨by linarith, by linarith [H0_gt, (abs_lt.1 ht).1, (abs_lt.1 ht).2]⟩
  -- Case split: if both `≥ L0`, `L0 - s₁ = L0 - s₂`; if both `≤ -L0`, `L0 + s₁ = L0 + s₂`;
  -- if both `∈ (-L0, L0)`: project `(profOut(s₂,t₂) - profOut(s₁,t₁))` onto mean tangent!
  by_cases h1 : L0 ≤ s₁
  · have ⟨hx1, hy1⟩ := (hreg s₁ t₁ ht₁).2.1 h1
    by_cases h2 : L0 ≤ s₂
    · rw [alphaP_of_ge h1, psi_of_ge h1, cos_pi_div_two] at hx
      rw [alphaP_of_ge h2, psi_of_ge h2, cos_pi_div_two] at hx
      linarith
    · exfalso
      rcases le_or_gt s₂ (-L0) with h2' | h2'
      · linarith [((hreg s₂ t₂ ht₂).2.2 h2').2]
      · linarith [(hreg s₂ t₂ ht₂).1 ⟨h2', not_le.1 h2⟩]
  · by_cases h1' : s₁ ≤ -L0
    · have ⟨hx1, hy1⟩ := (hreg s₁ t₁ ht₁).2.2 h1'
      by_cases h2' : s₂ ≤ -L0
      · rw [alphaP_of_le h1', psi_of_le h1', cos_neg, cos_pi_div_two] at hx
        rw [alphaP_of_le h2', psi_of_le h2', cos_neg, cos_pi_div_two] at hx
        linarith
      · exfalso
        rcases le_or_gt L0 s₂ with h2 | h2
        · linarith [((hreg s₂ t₂ ht₂).2.1 h2).2]
        · linarith [(hreg s₂ t₂ ht₂).1 ⟨not_le.1 h2', h2⟩]
    · -- `s₁ ∈ (-L0, L0)`, which forces `s₂ ∈ (-L0, L0)` too!
      have hs1 : s₁ ∈ Ioo (-L0) L0 := ⟨not_le.1 h1', not_le.1 h1⟩
      have hx1 : 0 < alphaP s₁ + t₁ * cos (psi s₁) := (hreg s₁ t₁ ht₁).1 hs1
      have hs2 : s₂ ∈ Ioo (-L0) L0 := by
        refine ⟨?_, ?_⟩
        · by_contra hc; linarith [((hreg s₂ t₂ ht₂).2.2 (not_lt.1 hc)).1]
        · by_contra hc; linarith [((hreg s₂ t₂ ht₂).2.1 (not_lt.1 hc)).1]
      -- Suppose `s₁ ≠ s₂`; WLOG `s₁ < s₂`. Note `|psi s₂ - psi s₁| ≤ |s₂ - s₁| / 16`.
      -- Even simpler! If `|s₂ - s₁| ≤ 8`: project along `T(s₁) = (-sin(psi s₁), cos(psi s₁))`!
      --   Let `φ(u) = -(alphaP u + t(u)*cos(psi u))*sin(psi s₁) + (betaP u + t(u)*sin(psi u))*cos(psi s₁)`
      --   where `t(u) = t₁ + (t₂ - t₁)*(u - s₁)/(s₂ - s₁)`:
      --   Check directly:
      --   `0 = -(dx)*sin ψ₁ + (dy)*cos ψ₁`
      --     `= ∫_{s₁}^{s₂} cos(ψ u - ψ₁) du + t₂ sin(ψ₂ - ψ₁)`!
      --   Since `0 ≤ ψ₂ - ψ₁ ≤ (s₂ - s₁)/16`:
      --   - `|t₂ sin(ψ₂ - ψ₁)| ≤ 3 * (ψ₂ - ψ₁) ≤ 3/16 * (s₂ - s₁)`!
      --   - If `s₂ - s₁ ≤ 16`: `0 ≤ ψ u - ψ₁ ≤ 1 < π/3`, so `cos(ψ u - ψ₁) ≥ 1/2`,
      --     hence `∫_{s₁}^{s₂} cos(ψ u - ψ₁) du ≥ 1/2 * (s₂ - s₁) > 3/16 * (s₂ - s₁)` — CONTRADICTION!!
      --   - If `s₂ - s₁ > 16`: compare `betaP s₂ - betaP s₁`!!
      --     `|t₂ sin ψ₂ - t₁ sin ψ₁| < 6`!
      --     Meanwhile `betaP s₂ - betaP s₁ = ∫_{s₁}^{s₂} cos(ψ u) du`:
      --     Since `s₂ - s₁ > 16`, `[s₁, s₂]` contains a subinterval of length `16` at distance from `0`...
      --     Even simpler: `ψ₂ - ψ₁ < π`, so `ψₘ := (ψ₁ + ψ₂)/2` has `|ψₘ| < π/2`; project along `(-sin ψₘ, cos ψₘ)`:
      --     `0 = ∫_{s₁}^{s₂} cos(ψ u - ψₘ) du + t₂ sin((ψ₂ - ψ₁)/2) + t₁ sin((ψ₂ - ψ₁)/2)`!!
      --     Since `ψ₁ ≤ ψ u ≤ ψ₂`, `|ψ u - ψₘ| ≤ (ψ₂ - ψ₁)/2 < π/2`!!
      --     Let `δ := (ψ₂ - ψ₁)/2 ∈ [0, π/2)`:
      --     For `u` with `|ψ u - ψₘ| ≤ π/3`: `cos(ψ u - ψₘ) ≥ 1/2`!
      --     In fact `cos(ψ u - ψₘ) ≥ cos δ` for ALL `u ∈ [s₁, s₂]`, AND `ψ₂ - ψ₁ ≤ (s₂ - s₁)/16`, so `s₂ - s₁ ≥ 32 * δ`!!
      --     - If `δ ≤ π/3`: `cos δ ≥ 1/2`, so `∫ ≥ (s₂ - s₁)/2 ≥ 16 * δ > 6 * δ ≥ (|t₁|+|t₂|) sin δ`!!
      --     - If `δ > π/3` (so `δ ∈ (π/3, π/2)`): on the subinterval `{u ∈ [s₁, s₂] : |ψ u - ψₘ| ≤ π/4}`,
      --       since `ψ` goes from `ψₘ - δ < ψₘ - π/3` to `ψₘ + δ > ψₘ + π/3` with `0 ≤ ψ' ≤ 1/16`,
      --       it takes length `≥ 16 * (π/2) = 8 * π > 24` to cross `[ψₘ - π/4, ψₘ + π/4]`, where `cos ≥ 1/2`,
      --       giving `∫ ≥ 24 * (1/2) = 12 > 6 ≥ |t₁| + |t₂|`!! **CONTRADICTION!!**
      by_contra hne
      have hwlog : ∀ a ta b tb : ℝ, a < b → |ta| < 3 → |tb| < 3 →
          profOut (a, ta) = profOut (b, tb) → False := by
        intro a ta b tb hab hta htb hab_eq
        set ψm := (psi a + psi b) / 2
        set δ := (psi b - psi a) / 2
        have hψ_mono : Monotone psi :=
          monotone_of_deriv_nonneg (fun u => (contDiff_psi.differentiable (by simp) u))
            (fun u => (deriv_psi_bounds u).1)
        have hψ_lip : ∀ u v, u ≤ v → psi v - psi u ≤ (v - u) / 16 := by
          intro u v huv
          have hm : Monotone (fun w => w / 16 - psi w) :=
            monotone_of_deriv_nonneg
              (fun w => ((hasDerivAt_id w).div_const 16).differentiableAt.sub
                (contDiff_psi.differentiable (by simp) w))
              (fun w => by
                have hd : HasDerivAt (fun z : ℝ => z / 16 - psi z) (1 / 16 - deriv psi w) w :=
                  ((hasDerivAt_id w).div_const 16).sub
                    (contDiff_psi.differentiable (by simp) w).hasDerivAt
                rw [hd.deriv]; linarith [(deriv_psi_bounds w).2])
          linarith [hm huv]
        have hδ_nn : 0 ≤ δ := by simp only [δ]; linarith [hψ_mono hab.le]
        have hδ_le : 32 * δ ≤ b - a := by simp only [δ]; linarith [hψ_lip a b hab.le]
        have hδ_lt : δ ≤ π / 2 := by
          simp only [δ]; linarith [(psi_mem_Icc a).1, (psi_mem_Icc b).2]
        have hcc : Continuous (fun u => cos (psi u - ψm)) :=
          continuous_cos.comp (contDiff_psi.continuous.sub continuous_const)
        have hftc : ∫ u in a..b, cos (psi u - ψm) =
            -(alphaP b - alphaP a) * sin ψm + (betaP b - betaP a) * cos ψm := by
          let F : ℝ → ℝ := fun u => -alphaP u * sin ψm + betaP u * cos ψm
          have hF : ∀ u ∈ Set.uIcc a b, HasDerivAt F (cos (psi u - ψm)) u := by
            intro u _
            refine (((hasDerivAt_alphaP u).neg.mul_const (sin ψm)).add
              ((hasDerivAt_betaP u).mul_const (cos ψm))).congr_deriv ?_
            rw [cos_sub]; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcc.intervalIntegrable _ _)]
          simp only [F]; ring
        have hbal : ∫ u in a..b, cos (psi u - ψm) = -(tb + ta) * sin δ := by
          have h1 := congrArg Prod.fst hab_eq
          have h2 := congrArg Prod.snd hab_eq
          simp only [profOut] at h1 h2
          have hba1 : alphaP b - alphaP a = ta * cos (psi a) - tb * cos (psi b) := by linarith
          have hba2 : betaP b - betaP a = ta * sin (psi a) - tb * sin (psi b) := by linarith
          rw [hftc, hba1, hba2]
          have ha_eq : psi a - ψm = -δ := by simp only [ψm, δ]; ring
          have hb_eq : psi b - ψm = δ := by simp only [ψm, δ]; ring
          have hsin_a : sin (psi a - ψm) = -sin δ := by rw [ha_eq, sin_neg]
          have hsin_b : sin (psi b - ψm) = sin δ := by rw [hb_eq]
          rw [sin_sub] at hsin_a hsin_b
          linear_combination ta * hsin_a - tb * hsin_b
        have hcos_nn : ∀ u ∈ Icc a b, 0 ≤ cos (psi u - ψm) := by
          intro u hu
          have h1 : psi a ≤ psi u := hψ_mono hu.1
          have h2 : psi u ≤ psi b := hψ_mono hu.2
          exact cos_nonneg_of_mem_Icc
            ⟨by simp only [ψm, δ] at *; linarith, by simp only [ψm, δ] at *; linarith⟩
        rcases le_or_gt δ (π / 3) with hsmall | hbig
        · have hlow : (b - a) / 2 ≤ ∫ u in a..b, cos (psi u - ψm) := by
            calc (b - a) / 2 = ∫ _ in a..b, (1 / 2 : ℝ) := by simp; ring
              _ ≤ ∫ u in a..b, cos (psi u - ψm) :=
                intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
                  (hcc.intervalIntegrable _ _) fun u hu => by
                    have h1 : |psi u - ψm| ≤ π / 3 := abs_le.2
                      ⟨by simp only [ψm, δ] at *; linarith [hψ_mono hu.1],
                       by simp only [ψm, δ] at *; linarith [hψ_mono hu.2]⟩
                    rw [← cos_abs, ← cos_pi_div_three]
                    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) h1
          have hup : -(tb + ta) * sin δ ≤ 6 * δ := by
            rcases eq_or_lt_of_le hδ_nn with h0 | hp
            · rw [← h0, sin_zero, mul_zero, mul_zero]
            · have hs_le : sin δ ≤ δ := (sin_lt hp).le
              have hs_nn : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi hδ_nn (by linarith [pi_pos])
              have ht_le : -(tb + ta) ≤ 6 := by linarith [(abs_lt.1 hta).1, (abs_lt.1 htb).1]
              calc -(tb + ta) * sin δ ≤ 6 * sin δ := mul_le_mul_of_nonneg_right ht_le hs_nn
                _ ≤ 6 * δ := by linarith
          have hpos_ba : 0 < b - a := by linarith
          linarith
        · have ha_lt : psi a < ψm - π / 3 := by simp only [ψm, δ] at hbig ⊢; linarith
          have hb_gt : ψm + π / 3 < psi b := by simp only [ψm, δ] at hbig ⊢; linarith
          obtain ⟨u₁, hu₁, hψ1⟩ := intermediate_value_Icc hab.le
            contDiff_psi.continuous.continuousOn ⟨ha_lt.le, by linarith [pi_pos]⟩
          obtain ⟨u₂, hu₂, hψ2⟩ := intermediate_value_Icc (a := u₁) (b := b) hu₁.2
            contDiff_psi.continuous.continuousOn ⟨by rw [hψ1]; linarith [pi_pos], hb_gt.le⟩
          have hlen : 32 * π / 3 ≤ u₂ - u₁ := by
            have := hψ_lip u₁ u₂ hu₂.1; rw [hψ1, hψ2] at this; linarith
          have hsub_int : (u₂ - u₁) / 2 ≤ ∫ u in a..b, cos (psi u - ψm) := by
            have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := a) (b := u₁)
              (c := b) (hcc.intervalIntegrable _ _) (hcc.intervalIntegrable _ _)
            have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := u₁) (b := u₂)
              (c := b) (hcc.intervalIntegrable _ _) (hcc.intervalIntegrable _ _)
            have hnn1 : 0 ≤ ∫ u in a..u₁, cos (psi u - ψm) :=
              intervalIntegral.integral_nonneg hu₁.1 fun u hu => hcos_nn u ⟨hu.1, hu.2.trans hu₁.2⟩
            have hnn3 : 0 ≤ ∫ u in u₂..b, cos (psi u - ψm) :=
              intervalIntegral.integral_nonneg hu₂.2 fun u hu =>
                hcos_nn u ⟨hu₁.1.trans (hu₂.1.trans hu.1), hu.2⟩
            have hmid : (u₂ - u₁) / 2 ≤ ∫ u in u₁..u₂, cos (psi u - ψm) := by
              calc (u₂ - u₁) / 2 = ∫ _ in u₁..u₂, (1 / 2 : ℝ) := by simp; ring
                _ ≤ ∫ u in u₁..u₂, cos (psi u - ψm) :=
                  intervalIntegral.integral_mono_on hu₂.1 intervalIntegrable_const
                    (hcc.intervalIntegrable _ _) fun u hu => by
                      have h1 : |psi u - ψm| ≤ π / 3 := abs_le.2
                        ⟨by linarith [hψ_mono hu.1], by linarith [hψ_mono hu.2]⟩
                      rw [← cos_abs, ← cos_pi_div_three]
                      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) h1
            linarith
          have hup : -(tb + ta) * sin δ < 6 := by
            have hs_nn : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi hδ_nn (by linarith [pi_pos])
            have hs_le : sin δ ≤ 1 := sin_le_one δ
            have ht_lt : -(tb + ta) < 6 := by linarith [(abs_lt.1 hta).1, (abs_lt.1 htb).1]
            rcases le_or_gt (-(tb + ta)) 0 with hnp | hpp
            · linarith [mul_nonpos_of_nonpos_of_nonneg hnp hs_nn]
            · calc -(tb + ta) * sin δ ≤ -(tb + ta) * 1 := mul_le_mul_of_nonneg_left hs_le hpp.le
                _ < 6 := by linarith
          linarith [pi_gt_three]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hwlog s₁ t₁ s₂ t₂ hlt ht₁ ht₂ heq
      · exact hwlog s₂ t₂ s₁ t₁ hgt ht₂ ht₁ heq.symm

lemma injOn_profOut : InjOn profOut (univ ×ˢ Ioo (-3 : ℝ) 3) := by
  rintro ⟨s₁, t₁⟩ ⟨_, ht₁⟩ ⟨s₂, t₂⟩ ⟨_, ht₂⟩ heq
  have ht₁' : |t₁| < 3 := abs_lt.2 ht₁
  have hs : s₁ = s₂ := by
    have h2 : sqDist2 (profOut (s₁, t₁)) (alphaP s₂, betaP s₂) = t₂ ^ 2 := by
      rw [heq, sqDist2_profOut_self]
    have h1 : t₁ ^ 2 ≤ t₂ ^ 2 := h2 ▸ (sqDist2_profOut_ge ht₁').1
    have h1' : t₂ ^ 2 ≤ t₁ ^ 2 := by
      have := (sqDist2_profOut_ge (s := s₂) (s' := s₁) (abs_lt.2 ht₂)).1
      rwa [← heq, sqDist2_profOut_self] at this
    exact ((sqDist2_profOut_ge ht₁').2 (by linarith)).symm
  subst hs
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  simp only [profOut] at h1 h2
  have hc : (t₁ - t₂) * cos (psi s₁) = 0 := by linarith
  have hsi : (t₁ - t₂) * sin (psi s₁) = 0 := by linarith
  have hdt : t₁ - t₂ = 0 := by
    have := cos_sq_add_sin_sq (psi s₁)
    have : (t₁ - t₂) ^ 2 * (cos (psi s₁) ^ 2 + sin (psi s₁) ^ 2) = 0 := by nlinarith
    rw [cos_sq_add_sin_sq, mul_one] at this
    exact sq_eq_zero_iff.1 this
  exact Prod.ext rfl (by linarith)

/-- Explicit derivative linear map of `profOut` at `(s, t)` and its explicit inverse when `|t| < 3`. -/
noncomputable def profOutFDeriv (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let s := p.1
  let t := p.2
  let k := 1 + t * deriv psi s
  ((-(k * sin (psi s))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    cos (psi s) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
  ((k * cos (psi s)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    sin (psi s) • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma hasFDerivAt_profOut (p : ℝ × ℝ) : HasFDerivAt profOut (profOutFDeriv p) p := by
  let f1 := ContinuousLinearMap.fst ℝ ℝ ℝ
  let f2 := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hpsi : HasFDerivAt (fun q : ℝ × ℝ => psi q.1) (deriv psi p.1 • f1) p :=
    (contDiff_psi.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p f1.hasFDerivAt
  have hal : HasFDerivAt (fun q : ℝ × ℝ => alphaP q.1) ((-sin (psi p.1)) • f1) p :=
    (hasDerivAt_alphaP p.1).comp_hasFDerivAt p f1.hasFDerivAt
  have hbe : HasFDerivAt (fun q : ℝ × ℝ => betaP q.1) (cos (psi p.1) • f1) p :=
    (hasDerivAt_betaP p.1).comp_hasFDerivAt p f1.hasFDerivAt
  have hc : HasFDerivAt (fun q : ℝ × ℝ => cos (psi q.1))
      ((-sin (psi p.1) * deriv psi p.1) • f1) p := by
    have h0 := (Real.hasDerivAt_cos (psi p.1)).comp_hasFDerivAt p hpsi
    exact h0.congr_fderiv (ContinuousLinearMap.ext fun q => by simp [f1]; ring)
  have hsi : HasFDerivAt (fun q : ℝ × ℝ => sin (psi q.1))
      ((cos (psi p.1) * deriv psi p.1) • f1) p := by
    have h0 := (Real.hasDerivAt_sin (psi p.1)).comp_hasFDerivAt p hpsi
    exact h0.congr_fderiv (ContinuousLinearMap.ext fun q => by simp [f1]; ring)
  have hfst : HasFDerivAt (fun q : ℝ × ℝ => (profOut q).1)
      ((-((1 + p.2 * deriv psi p.1) * sin (psi p.1))) • f1 + cos (psi p.1) • f2) p :=
    (hal.add (f2.hasFDerivAt.mul hc)).congr_fderiv
      (ContinuousLinearMap.ext fun q => by simp [f1, f2]; ring)
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ => (profOut q).2)
      (((1 + p.2 * deriv psi p.1) * cos (psi p.1)) • f1 + sin (psi p.1) • f2) p :=
    (hbe.add (f2.hasFDerivAt.mul hsi)).congr_fderiv
      (ContinuousLinearMap.ext fun q => by simp [f1, f2]; ring)
  exact hfst.prodMk hsnd

lemma det_fderiv_profOut (p : ℝ × ℝ) :
    |(fderiv ℝ profOut p).det| = |1 + p.2 * deriv psi p.1| := by
  rw [(hasFDerivAt_profOut p).fderiv]
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun q => ![q.1, q.2]
      invFun := fun v => (v 0, v 1)
      map_add' := fun q r => by ext i; fin_cases i <;> rfl
      map_smul' := fun c q => by ext i; fin_cases i <;> rfl
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.ofEquivFun e
  change |LinearMap.det (profOutFDeriv p).toLinearMap| = _
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  set k := 1 + p.2 * deriv psi p.1
  have h00 : LinearMap.toMatrix b b (profOutFDeriv p).toLinearMap 0 0 = -(k * sin (psi p.1)) := by
    simp [LinearMap.toMatrix_apply, b, e, profOutFDeriv, k]
  have h01 : LinearMap.toMatrix b b (profOutFDeriv p).toLinearMap 0 1 = cos (psi p.1) := by
    simp [LinearMap.toMatrix_apply, b, e, profOutFDeriv]
  have h10 : LinearMap.toMatrix b b (profOutFDeriv p).toLinearMap 1 0 = k * cos (psi p.1) := by
    simp [LinearMap.toMatrix_apply, b, e, profOutFDeriv, k]
  have h11 : LinearMap.toMatrix b b (profOutFDeriv p).toLinearMap 1 1 = sin (psi p.1) := by
    simp [LinearMap.toMatrix_apply, b, e, profOutFDeriv]
  rw [h00, h01, h10, h11]
  have hval : -(k * sin (psi p.1)) * sin (psi p.1) - cos (psi p.1) * (k * cos (psi p.1)) = -k := by
    calc _ = -k * (cos (psi p.1) ^ 2 + sin (psi p.1) ^ 2) := by ring
      _ = -k := by rw [cos_sq_add_sin_sq, mul_one]
  rw [hval, abs_neg]

lemma one_add_t_deriv_psi_pos {s t : ℝ} (ht : |t| < 3) : 0 < 1 + t * deriv psi s := by
  have ⟨h0, h1⟩ := deriv_psi_bounds s
  have ⟨ha, hb⟩ := abs_lt.1 ht
  nlinarith

noncomputable def profOutEquiv (p : ℝ × ℝ) (ht : |p.2| < 3) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let k := 1 + p.2 * deriv psi p.1
  let hk : k ≠ 0 := (one_add_t_deriv_psi_pos ht).ne'
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := (profOutFDeriv p).toLinearMap
      invFun := fun w =>
        (k⁻¹ * (-w.1 * sin (psi p.1) + w.2 * cos (psi p.1)),
          w.1 * cos (psi p.1) + w.2 * sin (psi p.1))
      left_inv := fun ⟨u, v⟩ => by
        have hcs := cos_sq_add_sin_sq (psi p.1)
        have happ : (profOutFDeriv p).toLinearMap (u, v) =
            (-k * sin (psi p.1) * u + cos (psi p.1) * v,
              k * cos (psi p.1) * u + sin (psi p.1) * v) := by
          ext
          · simp [profOutFDeriv, k]; try ring
          · simp [profOutFDeriv, k]; try ring
        change (fun w : ℝ × ℝ =>
            (k⁻¹ * (-w.1 * sin (psi p.1) + w.2 * cos (psi p.1)),
              w.1 * cos (psi p.1) + w.2 * sin (psi p.1)))
          ((profOutFDeriv p).toLinearMap (u, v)) = (u, v)
        rw [happ]
        ext
        · dsimp only; field_simp [hk]; linear_combination k * u * hcs
        · dsimp only; linear_combination v * hcs
      right_inv := fun ⟨x, y⟩ => by
        have hcs := cos_sq_add_sin_sq (psi p.1)
        set u0 := k⁻¹ * (-x * sin (psi p.1) + y * cos (psi p.1))
        set v0 := x * cos (psi p.1) + y * sin (psi p.1)
        have happ : (profOutFDeriv p).toLinearMap (u0, v0) =
            (-k * sin (psi p.1) * u0 + cos (psi p.1) * v0,
              k * cos (psi p.1) * u0 + sin (psi p.1) * v0) := by
          ext
          · simp [profOutFDeriv, k]; try ring
          · simp [profOutFDeriv, k]; try ring
        change (profOutFDeriv p).toLinearMap (u0, v0) = (x, y)
        rw [happ]
        ext
        · dsimp only [u0, v0]; field_simp [hk]; linear_combination x * hcs
        · dsimp only [u0, v0]; field_simp [hk]; linear_combination y * hcs }

lemma exists_open_smooth_inv_profOut (s t : ℝ) (ht : |t| < 3) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (s, t) ∈ e.source ∧ e.source ⊆ univ ×ˢ Ioo (-3 : ℝ) 3 ∧
      (∀ q ∈ e.source, e q = profOut q) ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  set p : ℝ × ℝ := (s, t)
  have hpt : |p.2| < 3 := ht
  have hstrict : HasStrictFDerivAt profOut (profOutEquiv p hpt : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
    have hs := contDiff_profOut.contDiffAt (x := p) |>.hasStrictFDerivAt (by simp)
    rwa [(hasFDerivAt_profOut p).fderiv] at hs
  let e0 := hstrict.toOpenPartialHomeomorph profOut
  let e := e0.restrOpen (univ ×ˢ Ioo (-3 : ℝ) 3) (isOpen_univ.prod isOpen_Ioo)
  refine ⟨e, ⟨hstrict.mem_toOpenPartialHomeomorph_source, trivial, abs_lt.1 ht⟩,
    fun _ hx => hx.2, fun _ _ => rfl, ?_⟩
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  set q := e.symm y
  have hqs : q ∈ e.source := e.map_target hy
  have hqt : |q.2| < 3 := abs_lt.2 hqs.2.2
  have hy0 : y ∈ e0.target := by
    have : e q = y := e.right_inv hy
    rw [← this]; exact e0.map_source hqs.1
  have hfdq : HasFDerivAt profOut (profOutEquiv q hqt : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q :=
    hasFDerivAt_profOut q
  exact e0.contDiffAt_symm hy0 hfdq contDiff_profOut.contDiffAt

/-- Also cover the `x > 0` open image: `profOut '' (Ioo (-L0) L0 ×ˢ Ioo (-u) u) =
{w ∈ profOut '' (univ ×ˢ Ioo (-u) u) | 0 < w.1}` for `0 < u ≤ 3`! -/
lemma profOut_pos_iff {s t : ℝ} (ht : |t| < 3) :
    0 < (profOut (s, t)).1 ↔ s ∈ Ioo (-L0) L0 := by
  constructor
  · intro hpos
    refine ⟨?_, ?_⟩
    · by_contra h; rw [not_lt] at h
      simp only [profOut, alphaP_of_le h, psi_of_le h, cos_neg, cos_pi_div_two] at hpos; linarith
    · by_contra h; rw [not_lt] at h
      simp only [profOut, alphaP_of_ge h, psi_of_ge h, cos_pi_div_two] at hpos; linarith
  · intro hs; exact alphaP_add_t_cos_pos hs ht.le

/-! #### 2-holed pancake `Σ₂ ⊂ ℝ³` and its radius-`1` tube `M₁ ⊂ ℝ⁴` -/

noncomputable def Rin : ℝ := L0 + 10
noncomputable def Chole : ℝ := 3 * Rin
noncomputable def Rout : ℝ := 6 * Rin

lemma Rin_ge : 34 ≤ Rin := by unfold Rin; linarith [L0_ge]

def plateD : Set (ℝ × ℝ) :=
  {q | q.1 ^ 2 + q.2 ^ 2 ≤ Rout ^ 2 ∧
       Rin ^ 2 ≤ (q.1 - Chole) ^ 2 + q.2 ^ 2 ∧
       Rin ^ 2 ≤ (q.1 + Chole) ^ 2 + q.2 ^ 2}

def plateDo : Set (ℝ × ℝ) :=
  {q | q.1 ^ 2 + q.2 ^ 2 < Rout ^ 2 ∧
       Rin ^ 2 < (q.1 - Chole) ^ 2 + q.2 ^ 2 ∧
       Rin ^ 2 < (q.1 + Chole) ^ 2 + q.2 ^ 2}

lemma volume_circle_r2 (c0 R : ℝ) :
    volume {q : ℝ × ℝ | (q.1 - c0) ^ 2 + q.2 ^ 2 = R ^ 2} = 0 := by
  have hshift : {q : ℝ × ℝ | (q.1 - c0) ^ 2 + q.2 ^ 2 = R ^ 2} =
      (fun q : ℝ × ℝ => (q.1 - c0, q.2)) ⁻¹' {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = R ^ 2} := rfl
  have hmp : MeasurePreserving (fun q : ℝ × ℝ => q - (c0, (0 : ℝ))) volume volume :=
    measurePreserving_sub_right volume (c0, (0 : ℝ))
  have heq : (fun q : ℝ × ℝ => (q.1 - c0, q.2)) = (fun q : ℝ × ℝ => q - (c0, (0 : ℝ))) := by
    ext q <;> simp
  have hm : MeasurableSet {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = R ^ 2} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [hshift, heq, hmp.measure_preimage hm.nullMeasurableSet]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) bot_le
  rw [zero_add]
  set δ := ε.toReal / (2 * π + 1)
  by_cases htop : ε = ⊤
  · simp [htop]
  · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    have hδ : 0 < δ := div_pos hεr (by positivity)
    have hsub : {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = R ^ 2} ⊆
        {q : ℝ × ℝ | R ^ 2 - δ < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < R ^ 2 + δ} :=
      fun q (hq : q.1 ^ 2 + q.2 ^ 2 = R ^ 2) => ⟨by linarith, by linarith⟩
    refine (measure_mono hsub).trans ?_
    rw [volume_annulus_r2, max_eq_right (by nlinarith [sq_nonneg R])]
    have hle : max 0 (R ^ 2 - δ) ≥ R ^ 2 - δ := le_max_right 0 _
    have hbound : π * (R ^ 2 + δ - max 0 (R ^ 2 - δ)) ≤ ε.toReal := by
      have h1 : π * (R ^ 2 + δ - max 0 (R ^ 2 - δ)) ≤ 2 * π * δ := by nlinarith [pi_pos]
      have h2 : 2 * π * δ ≤ (2 * π + 1) * δ := by nlinarith [pi_pos]
      have h3 : (2 * π + 1) * δ = ε.toReal := mul_div_cancel₀ _ (by positivity)
      linarith
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal hbound

lemma isOpen_plateDo : IsOpen plateDo :=
  (isOpen_lt (f := fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (by fun_prop) continuous_const).inter
    ((isOpen_lt (g := fun q : ℝ × ℝ => (q.1 - Chole) ^ 2 + q.2 ^ 2)
        continuous_const (by fun_prop)).inter
      (isOpen_lt (g := fun q : ℝ × ℝ => (q.1 + Chole) ^ 2 + q.2 ^ 2)
        continuous_const (by fun_prop)))

lemma volume_plateDo_finite : volume plateDo ≠ ⊤ := by
  have hsub : plateDo ⊆ {q : ℝ × ℝ | -1 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < Rout ^ 2} :=
    fun q hq => ⟨by linarith [sq_nonneg q.1, sq_nonneg q.2], hq.1⟩
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [volume_annulus_r2]; exact ENNReal.ofReal_ne_top

lemma volume_real_plateDo_gt : 1000 * π < volume.real plateDo := by
  -- Contains the disk `{q | q.1^2 + (q.2 - 3*Rin)^2 < Rin^2}` of area `π * Rin^2 ≥ 1156 * π`!
  let D1 : Set (ℝ × ℝ) := {q | q.1 ^ 2 + (q.2 - 3 * Rin) ^ 2 < Rin ^ 2}
  have hR : 34 ≤ Rin := Rin_ge
  have hsub : D1 ⊆ plateDo := by
    intro q (hq : q.1 ^ 2 + (q.2 - 3 * Rin) ^ 2 < Rin ^ 2)
    have hq1 : |q.1| < Rin := by
      have : q.1 ^ 2 < Rin ^ 2 := by nlinarith [sq_nonneg (q.2 - 3 * Rin)]
      exact abs_lt.2 (by
        have h := abs_lt.1 (sq_lt_sq.1 this); rw [abs_of_pos (by linarith)] at h; exact h)
    have hq2 : 2 * Rin < q.2 ∧ q.2 < 4 * Rin := by
      have : (q.2 - 3 * Rin) ^ 2 < Rin ^ 2 := by nlinarith [sq_nonneg q.1]
      have h := abs_lt.1 (sq_lt_sq.1 this); rw [abs_of_pos (by linarith)] at h
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold Rout; nlinarith [abs_lt.1 hq1]
    · nlinarith [sq_nonneg (q.1 - Chole)]
    · nlinarith [sq_nonneg (q.1 + Chole)]
  have hD1 : volume D1 = ENNReal.ofReal (π * Rin ^ 2) := by
    let D0 : Set (ℝ × ℝ) := {q | -1 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < Rin ^ 2}
    have hpre : D1 = (fun q : ℝ × ℝ => q - (0, 3 * Rin)) ⁻¹' D0 := by
      ext q; simp only [D1, D0, mem_preimage, mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub, sub_zero]
      exact ⟨fun h => ⟨by nlinarith [sq_nonneg q.1, sq_nonneg (q.2 - 3 * Rin)], h⟩, fun h => h.2⟩
    have hm : MeasurableSet D0 :=
      ((isOpen_lt (g := fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) continuous_const (by fun_prop)).inter
        (isOpen_lt (f := fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2)
          (by fun_prop) continuous_const)).measurableSet
    rw [hpre, (measurePreserving_sub_right volume (0, 3 * Rin)).measure_preimage hm.nullMeasurableSet,
      volume_annulus_r2, max_eq_right (by positivity), max_eq_left (by norm_num), sub_zero]
  have hle : volume.real D1 ≤ volume.real plateDo :=
    ENNReal.toReal_mono volume_plateDo_finite (measure_mono hsub)
  have hle' : π * Rin ^ 2 ≤ volume.real plateDo := by
    rwa [Measure.real, hD1, ENNReal.toReal_ofReal (by positivity)] at hle
  have hR2 : (1000 : ℝ) < Rin ^ 2 := by nlinarith [Rin_ge]
  nlinarith [pi_pos]

lemma isConnected_plateD : IsConnected plateD := by
  have hR : 34 ≤ Rin := Rin_ge
  refine ⟨⟨(0, 0), by unfold Rout; nlinarith, by unfold Chole; nlinarith,
    by unfold Chole; nlinarith⟩, ?_⟩
  -- Every `q ∈ plateD` connects in `plateD` to the upper point `(0, 3 * Rin)`!
  -- Specifically: move radially around `(Chole, 0)` or `(-Chole, 0)` if `|q.2| < Rin`, or vertically to `y = √(Rout^2 - q.1^2)` then along the outer circle `Rout` to `(0, Rout)`!
  -- Even simpler: every `q ∈ plateD` with `q.2 ≥ 0` moves vertically UP to `(q.1, √(Rout^2 - q.1^2))` (increasing `q.2^2` preserves `≥ Rin^2`, keeping `q.1^2 + y^2 ≤ Rout^2`!), then along the upper outer semicircle to `(0, Rout)`!
  -- Every `q ∈ plateD` with `q.2 ≤ 0` moves vertically DOWN to `(q.1, -√(Rout^2 - q.1^2))`, then along the lower outer semicircle to `(Rout, 0)` = end of upper outer semicircle!!
  have houter : ∀ θ : ℝ, (Rout * cos θ, Rout * sin θ) ∈ plateD := by
    intro θ
    have hcs := cos_sq_add_sin_sq θ
    have h1 : (Rout * cos θ) ^ 2 + (Rout * sin θ) ^ 2 = Rout ^ 2 := by
      calc _ = Rout ^ 2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
        _ = Rout ^ 2 := by rw [hcs, mul_one]
    have hc : |cos θ| ≤ 1 := abs_cos_le_one θ
    refine ⟨h1.le, ?_, ?_⟩
    · have : (Rout * cos θ - Chole) ^ 2 + (Rout * sin θ) ^ 2 =
          Rout ^ 2 + Chole ^ 2 - 2 * Rout * Chole * cos θ := by linarith
      rw [this]; unfold Rout Chole; nlinarith [abs_le.1 hc]
    · have : (Rout * cos θ + Chole) ^ 2 + (Rout * sin θ) ^ 2 =
          Rout ^ 2 + Chole ^ 2 + 2 * Rout * Chole * cos θ := by linarith
      rw [this]; unfold Rout Chole; nlinarith [abs_le.1 hc]
  let p0 : ℝ × ℝ := (Rout, 0)
  have hp0 : p0 ∈ plateD := by simpa [p0] using houter 0
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have hjoin : ∀ q ∈ plateD, ∃ S : Set (ℝ × ℝ), S ⊆ plateD ∧ IsPreconnected S ∧ p0 ∈ S ∧ q ∈ S := by
    intro q hq
    set ytop := √(Rout ^ 2 - q.1 ^ 2)
    have hnn : 0 ≤ Rout ^ 2 - q.1 ^ 2 := by nlinarith [hq.1, sq_nonneg q.2]
    have hytop2 : q.1 ^ 2 + ytop ^ 2 = Rout ^ 2 := by simp [ytop, sq_sqrt hnn]
    let circ : Set (ℝ × ℝ) := (fun θ : ℝ => (Rout * cos θ, Rout * sin θ)) '' Icc (-π) π
    have hcirc_sub : circ ⊆ plateD := by rintro _ ⟨θ, _, rfl⟩; exact houter θ
    have hcirc_pre : IsPreconnected circ :=
      (isPreconnected_Icc).image _ (by fun_prop)
    have hp0_circ : p0 ∈ circ := ⟨0, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, by simp [p0]⟩
    have hmem_circ : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 = Rout ^ 2 → w ∈ circ := by
      intro w hw
      have hRo : 0 < Rout := by unfold Rout; linarith
      refine ⟨Complex.arg ⟨w.1, w.2⟩, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
      have hn : ‖(⟨w.1, w.2⟩ : ℂ)‖ = Rout := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp only [← sq, hw, sqrt_sq hRo.le]
      ext
      · simp [← hn]
      · simp [← hn]
    rcases le_total 0 q.2 with hq2 | hq2
    · have hle : q.2 ≤ ytop := le_sqrt_of_sq_le (by linarith [hq.1])
      let seg : Set (ℝ × ℝ) := (fun y : ℝ => (q.1, y)) '' Icc q.2 ytop
      have hseg_sub : seg ⊆ plateD := by
        rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
        have hy_sq : q.2 ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith) hy1
        have hy_up : y ^ 2 ≤ Rout ^ 2 - q.1 ^ 2 := by
          calc y ^ 2 ≤ ytop ^ 2 := sq_le_sq' (by linarith) hy2
            _ = Rout ^ 2 - q.1 ^ 2 := sq_sqrt hnn
        exact ⟨by linarith, by linarith [hq.2.1], by linarith [hq.2.2]⟩
      refine ⟨circ ∪ seg, union_subset hcirc_sub hseg_sub,
        hcirc_pre.union' ⟨(q.1, ytop), hmem_circ _ hytop2, ⟨ytop, ⟨hle, le_rfl⟩, rfl⟩⟩
          (isPreconnected_Icc.image _ (by fun_prop)),
        Or.inl hp0_circ, Or.inr ⟨q.2, ⟨le_rfl, hle⟩, rfl⟩⟩
    · have hge : -ytop ≤ q.2 := by
        have : -q.2 ≤ ytop := le_sqrt_of_sq_le (by linarith [hq.1]); linarith
      let seg : Set (ℝ × ℝ) := (fun y : ℝ => (q.1, y)) '' Icc (-ytop) q.2
      have hseg_sub : seg ⊆ plateD := by
        rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
        have hy_sq : q.2 ^ 2 ≤ y ^ 2 := by nlinarith
        have hy_up : y ^ 2 ≤ Rout ^ 2 - q.1 ^ 2 := by
          have : y ^ 2 ≤ ytop ^ 2 := by nlinarith
          rwa [sq_sqrt hnn] at this
        exact ⟨by linarith, by linarith [hq.2.1], by linarith [hq.2.2]⟩
      refine ⟨circ ∪ seg, union_subset hcirc_sub hseg_sub,
        hcirc_pre.union' ⟨(q.1, -ytop), hmem_circ _ (by simp [hytop2]),
          ⟨-ytop, ⟨le_rfl, hge⟩, rfl⟩⟩
          (isPreconnected_Icc.image _ (by fun_prop)),
        Or.inl hp0_circ, Or.inr ⟨q.2, ⟨hge, le_rfl⟩, rfl⟩⟩
  obtain ⟨Sa, hSa, hpa, h0a, haS⟩ := hjoin a ha
  obtain ⟨Sb, hSb, hpb, h0b, hbS⟩ := hjoin b hb
  exact ⟨Sa ∪ Sb, union_subset hSa hSb, Or.inl haS, Or.inr hbS,
    hpa.union' ⟨p0, h0a, h0b⟩ hpb⟩

def plateTop : Set (Euclidean 3) := {y | (y 0, y 1) ∈ plateD ∧ y 2 = H0}
def plateBot : Set (Euclidean 3) := {y | (y 0, y 1) ∈ plateD ∧ y 2 = -H0}

def rimOut : Set (Euclidean 3) :=
  {y | ∃ s ∈ Icc (-L0) L0, √(y 0 ^ 2 + y 1 ^ 2) = Rout + alphaP s ∧ y 2 = betaP s}

def rimHole (c : ℝ) : Set (Euclidean 3) :=
  {y | ∃ s ∈ Icc (-L0) L0, √((y 0 - c) ^ 2 + y 1 ^ 2) = Rin - alphaP s ∧ y 2 = betaP s}

def Sigma2 : Set (Euclidean 3) :=
  plateTop ∪ plateBot ∪ rimOut ∪ rimHole Chole ∪ rimHole (-Chole)

lemma isCompact_plateD : IsCompact plateD := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (f := fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2)
        (by fun_prop) continuous_const).inter
      ((isClosed_le (g := fun q : ℝ × ℝ => (q.1 - Chole) ^ 2 + q.2 ^ 2)
          continuous_const (by fun_prop)).inter
        (isClosed_le (g := fun q : ℝ × ℝ => (q.1 + Chole) ^ 2 + q.2 ^ 2)
          continuous_const (by fun_prop)))
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨Rout, fun q hq => ?_⟩
    have hRo : 0 ≤ Rout := by unfold Rout; linarith [Rin_ge]
    rw [Prod.norm_def]
    exact max_le (abs_le.2 ⟨by nlinarith [hq.1, sq_nonneg q.2], by nlinarith [hq.1, sq_nonneg q.2]⟩)
      (abs_le.2 ⟨by nlinarith [hq.1, sq_nonneg q.1], by nlinarith [hq.1, sq_nonneg q.1]⟩)

lemma rim_eq_image (c R sign : ℝ) (hpos : ∀ s ∈ Icc (-L0) L0, 0 ≤ R + sign * alphaP s) :
    {y : Euclidean 3 | ∃ s ∈ Icc (-L0) L0,
      √((y 0 - c) ^ 2 + y 1 ^ 2) = R + sign * alphaP s ∧ y 2 = betaP s} =
    (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![c + (R + sign * alphaP p.1) * cos p.2,
        (R + sign * alphaP p.1) * sin p.2, betaP p.1]) ''
      (Icc (-L0) L0 ×ˢ Icc (-π) π) := by
  ext y
  constructor
  · rintro ⟨s, hs, hρ, hz⟩
    set θ := Complex.arg ⟨y 0 - c, y 1⟩
    have hn : ‖(⟨y 0 - c, y 1⟩ : ℂ)‖ = R + sign * alphaP s := by
      rw [← hρ, Complex.norm_def, Complex.normSq_apply]; simp [sq]
    have hc1 : (R + sign * alphaP s) * cos θ = y 0 - c := by
      rw [← hn, Complex.norm_mul_cos_arg]
    have hs1 : (R + sign * alphaP s) * sin θ = y 1 := by
      rw [← hn, Complex.norm_mul_sin_arg]
    refine ⟨(s, θ), ⟨hs, (Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
    ext i; fin_cases i <;> simp [hc1, hs1, hz]
  · rintro ⟨⟨s, θ⟩, ⟨hs, _⟩, rfl⟩
    refine ⟨s, hs, ?_, rfl⟩
    change √((c + (R + sign * alphaP s) * cos θ - c) ^ 2 +
      ((R + sign * alphaP s) * sin θ) ^ 2) = R + sign * alphaP s
    have hsq : (c + (R + sign * alphaP s) * cos θ - c) ^ 2 +
        ((R + sign * alphaP s) * sin θ) ^ 2 = (R + sign * alphaP s) ^ 2 := by
      calc _ = (R + sign * alphaP s) ^ 2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
        _ = _ := by rw [cos_sq_add_sin_sq, mul_one]
    rw [hsq, sqrt_sq (hpos s hs)]

lemma isCompact_and_isConnected_rim (c R sign : ℝ)
    (hpos : ∀ s ∈ Icc (-L0) L0, 0 ≤ R + sign * alphaP s) :
    IsCompact {y : Euclidean 3 | ∃ s ∈ Icc (-L0) L0,
      √((y 0 - c) ^ 2 + y 1 ^ 2) = R + sign * alphaP s ∧ y 2 = betaP s} ∧
    IsConnected {y : Euclidean 3 | ∃ s ∈ Icc (-L0) L0,
      √((y 0 - c) ^ 2 + y 1 ^ 2) = R + sign * alphaP s ∧ y 2 = betaP s} := by
  rw [rim_eq_image c R sign hpos]
  have hcont : Continuous (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![c + (R + sign * alphaP p.1) * cos p.2,
        (R + sign * alphaP p.1) * sin p.2, betaP p.1]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    have ha : Continuous (fun p : ℝ × ℝ => alphaP p.1) := contDiff_alphaP.continuous.comp continuous_fst
    have hb : Continuous (fun p : ℝ × ℝ => betaP p.1) := contDiff_betaP.continuous.comp continuous_fst
    fin_cases i
    · exact continuous_const.add ((continuous_const.add (continuous_const.mul ha)).mul
        (continuous_cos.comp continuous_snd))
    · exact (continuous_const.add (continuous_const.mul ha)).mul
        (continuous_sin.comp continuous_snd)
    · exact hb
  exact ⟨(isCompact_Icc.prod isCompact_Icc).image hcont,
    ((isConnected_Icc (by linarith [L0_pos])).prod
      (isConnected_Icc (by linarith [pi_pos]))).image _ hcont.continuousOn⟩

lemma isCompact_Sigma2 : IsCompact Sigma2 := by
  have hplate : ∀ z0 : ℝ, IsCompact {y : Euclidean 3 | (y 0, y 1) ∈ plateD ∧ y 2 = z0} := by
    intro z0
    have heq : {y : Euclidean 3 | (y 0, y 1) ∈ plateD ∧ y 2 = z0} =
        (fun q : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![q.1, q.2, z0]) '' plateD := by
      ext y; constructor
      · rintro ⟨hq, hz⟩; refine ⟨(y 0, y 1), hq, ?_⟩; ext i; fin_cases i <;> simp [hz]
      · rintro ⟨q, hq, rfl⟩; exact ⟨hq, rfl⟩
    rw [heq]
    refine isCompact_plateD.image ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hout : IsCompact rimOut := by
    have := (isCompact_and_isConnected_rim 0 Rout 1 (fun s hs => by
      have : 0 ≤ alphaP s := by
        rcases eq_or_lt_of_le hs.1 with rfl | h1
        · simp [alphaP_of_le le_rfl]
        · rcases eq_or_lt_of_le hs.2 with rfl | h2
          · simp [alphaP_of_ge le_rfl]
          · exact (alphaP_pos ⟨h1, h2⟩).le
      unfold Rout; linarith [Rin_ge])).1
    simpa [rimOut] using this
  have hhole : ∀ c : ℝ, IsCompact (rimHole c) := fun c => by
    have := (isCompact_and_isConnected_rim c Rin (-1) (fun s hs => by
      unfold Rin; linarith [alphaP_le_L0 hs])).1
    simpa [rimHole, sub_eq_add_neg] using this
  exact ((((hplate H0).union (hplate (-H0))).union hout).union (hhole Chole)).union (hhole (-Chole))

lemma isConnected_Sigma2 : IsConnected Sigma2 := by
  have hplate : ∀ z0 : ℝ, IsConnected {y : Euclidean 3 | (y 0, y 1) ∈ plateD ∧ y 2 = z0} := by
    intro z0
    have heq : {y : Euclidean 3 | (y 0, y 1) ∈ plateD ∧ y 2 = z0} =
        (fun q : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![q.1, q.2, z0]) '' plateD := by
      ext y; constructor
      · rintro ⟨hq, hz⟩; refine ⟨(y 0, y 1), hq, ?_⟩; ext i; fin_cases i <;> simp [hz]
      · rintro ⟨q, hq, rfl⟩; exact ⟨hq, rfl⟩
    rw [heq]
    refine isConnected_plateD.image _
      (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).continuousOn)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hout : IsConnected rimOut := by
    have := (isCompact_and_isConnected_rim 0 Rout 1 (fun s hs => by
      have : 0 ≤ alphaP s := by
        rcases eq_or_lt_of_le hs.1 with rfl | h1
        · simp [alphaP_of_le le_rfl]
        · rcases eq_or_lt_of_le hs.2 with rfl | h2
          · simp [alphaP_of_ge le_rfl]
          · exact (alphaP_pos ⟨h1, h2⟩).le
      unfold Rout; linarith [Rin_ge])).2
    simpa [rimOut] using this
  have hhole : ∀ c : ℝ, IsConnected (rimHole c) := fun c => by
    have := (isCompact_and_isConnected_rim c Rin (-1) (fun s hs => by
      unfold Rin; linarith [alphaP_le_L0 hs])).2
    simpa [rimHole, sub_eq_add_neg] using this
  have icUnion : ∀ {A B : Set (Euclidean 3)}, IsConnected A → IsConnected B →
      (A ∩ B).Nonempty → IsConnected (A ∪ B) :=
    fun hA hB ⟨w, hwA, hwB⟩ => ⟨⟨w, Or.inl hwA⟩, hA.isPreconnected.union' ⟨w, hwA, hwB⟩ hB.isPreconnected⟩
  have hR : 34 ≤ Rin := Rin_ge
  have hRo_pos : 0 ≤ Rout := by unfold Rout; linarith
  have hRi_pos : 0 ≤ Rin := by linarith
  let pTopOut : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Rout, 0, H0]
  have h1 : IsConnected (plateTop ∪ rimOut) :=
    icUnion (hplate H0) hout ⟨pTopOut, ⟨
      ⟨⟨by simp [pTopOut], by simp [pTopOut]; unfold Rout Chole; nlinarith,
        by simp [pTopOut]; unfold Rout Chole; nlinarith⟩, rfl⟩,
      ⟨L0, ⟨by linarith [L0_pos], le_rfl⟩,
        by simp [pTopOut, alphaP_of_ge le_rfl, sqrt_sq hRo_pos],
        by simp [pTopOut, H0]⟩⟩⟩
  have h2 : IsConnected (plateTop ∪ plateBot ∪ rimOut) := by
    rw [union_right_comm]
    refine icUnion h1 (hplate (-H0)) ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Rout, 0, -H0], ⟨
      Or.inr ⟨-L0, ⟨le_rfl, by linarith [L0_pos]⟩,
        by simp [alphaP_of_le le_rfl, sqrt_sq hRo_pos],
        by simp [betaP_of_le le_rfl]⟩,
      ⟨⟨by simp, by simp; unfold Rout Chole; nlinarith,
        by simp; unfold Rout Chole; nlinarith⟩, rfl⟩⟩⟩
  have h3 : IsConnected (plateTop ∪ plateBot ∪ rimOut ∪ rimHole Chole) :=
    icUnion h2 (hhole Chole) ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Chole + Rin, 0, H0], ⟨
      Or.inl (Or.inl ⟨⟨by simp; unfold Rout Chole; nlinarith,
        by simp, by simp; unfold Chole; nlinarith⟩, rfl⟩),
      ⟨L0, ⟨by linarith [L0_pos], le_rfl⟩,
        by simp [alphaP_of_ge le_rfl, sqrt_sq hRi_pos], by simp [H0]⟩⟩⟩
  exact icUnion h3 (hhole (-Chole)) ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-Chole + Rin, 0, H0], ⟨
    Or.inl (Or.inl (Or.inl ⟨⟨by simp; unfold Rout Chole; nlinarith,
      by simp; unfold Chole; nlinarith, by simp⟩, rfl⟩)),
    ⟨L0, ⟨by linarith [L0_pos], le_rfl⟩,
      by simp [alphaP_of_ge le_rfl, sqrt_sq hRi_pos], by simp [H0]⟩⟩⟩

/-! #### Exact distance and zone decomposition of `T₃(Σ₂, 3)` -/

/-- For any `c, R, sign` with `sign ^ 2 = 1`, if `(sign * (ρ_c(y) - R), y 2) = profOut (s, t)` with
`|s| < L0 + 10` and `|t| < 3`, then `infDist y Sigma2 = |t|`, for `(c, R, sign) ∈
{(0, Rout, 1), (Chole, Rin, -1), (-Chole, Rin, -1)}`. -/
lemma alphaP_nonneg_of_mem_Icc {s : ℝ} (hs : s ∈ Icc (-L0) L0) : 0 ≤ alphaP s := by
  rcases eq_or_lt_of_le hs.1 with rfl | h1
  · rw [alphaP_of_le le_rfl, add_neg_cancel]
  · rcases eq_or_lt_of_le hs.2 with rfl | h2
    · rw [alphaP_of_ge le_rfl, sub_self]
    · exact (alphaP_pos ⟨h1, h2⟩).le

lemma rim_out_to_hole_ge_three (q0 q1 a ρ c : ℝ) (ha0 : 0 ≤ a) (hC : |c| = Chole)
    (hq : √(q0 ^ 2 + q1 ^ 2) = Rout + a) (hρ : ρ < Rin + 10) :
    3 ≤ |ρ - √((q0 - c) ^ 2 + q1 ^ 2)| := by
  have hR : 34 ≤ Rin := Rin_ge
  have hb := (abs_le.1 (sqrt_sub_sqrt_le_sqrt2 (a₁ := q0) (a₂ := q1) (b₁ := q0 - c) (b₂ := q1))).2
  rw [show (q0 - (q0 - c)) ^ 2 + (q1 - q1) ^ 2 = c ^ 2 by ring, sqrt_sq_eq_abs, hC, hq] at hb
  have hrc : Rout = 6 * Rin ∧ Chole = 3 * Rin := ⟨rfl, rfl⟩
  have h3 : 3 ≤ √((q0 - c) ^ 2 + q1 ^ 2) - ρ := by linarith [hrc.1, hrc.2]
  exact le_trans h3 (by rw [← abs_neg, neg_sub]; exact le_abs_self _)

lemma rim_hole_to_out_ge_three (q0 q1 a ρ c : ℝ) (ha0 : 0 ≤ a) (hC : |c| = Chole)
    (hq : √((q0 - c) ^ 2 + q1 ^ 2) = Rin - a) (hρ : Rout - 10 < ρ) :
    3 ≤ |ρ - √(q0 ^ 2 + q1 ^ 2)| := by
  have hR : 34 ≤ Rin := Rin_ge
  have hb := (abs_le.1 (sqrt_sub_sqrt_le_sqrt2 (a₁ := q0) (a₂ := q1) (b₁ := q0 - c) (b₂ := q1))).2
  rw [show (q0 - (q0 - c)) ^ 2 + (q1 - q1) ^ 2 = c ^ 2 by ring, sqrt_sq_eq_abs, hC, hq] at hb
  have hrc : Rout = 6 * Rin ∧ Chole = 3 * Rin := ⟨rfl, rfl⟩
  exact le_trans (show 3 ≤ ρ - √(q0 ^ 2 + q1 ^ 2) by linarith [hrc.1, hrc.2]) (le_abs_self _)

lemma rim_hole_to_other_hole_ge_three (q0 q1 a ρ c : ℝ) (ha0 : 0 ≤ a) (hC : |c| = Chole)
    (hq : √((q0 - c) ^ 2 + q1 ^ 2) = Rin - a) (hρ : ρ < Rin + 10) :
    3 ≤ |ρ - √((q0 - -c) ^ 2 + q1 ^ 2)| := by
  have hR : 34 ≤ Rin := Rin_ge
  have hb := (abs_le.1 (sqrt_sub_sqrt_le_sqrt2
    (a₁ := -2 * c) (a₂ := 0) (b₁ := q0 - c) (b₂ := q1))).2
  have h2c : √((-2 * c) ^ 2 + (0 : ℝ) ^ 2) = 2 * Chole := by
    rw [show (-2 * c) ^ 2 + (0 : ℝ) ^ 2 = (2 * c) ^ 2 by ring, sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), hC]
  have hsub : (-2 * c - (q0 - c)) ^ 2 + (0 - q1) ^ 2 = (q0 - -c) ^ 2 + q1 ^ 2 := by ring
  rw [h2c, hsub, hq] at hb
  have hrc : Chole = 3 * Rin := rfl
  have h3 : 3 ≤ √((q0 - -c) ^ 2 + q1 ^ 2) - ρ := by linarith
  exact le_trans h3 (by rw [← abs_neg, neg_sub]; exact le_abs_self _)

lemma infDist_Sigma2_of_profOut {c R sign : ℝ}
    (hcase : (c = 0 ∧ R = Rout ∧ sign = 1) ∨
      (c = Chole ∧ R = Rin ∧ sign = -1) ∨ (c = -Chole ∧ R = Rin ∧ sign = -1))
    {y : Euclidean 3} {s t : ℝ} (hs : |s| < L0 + 10) (ht : |t| < 3)
    (hprof : (sign * (√((y 0 - c) ^ 2 + y 1 ^ 2) - R), y 2) = profOut (s, t)) :
    infDist y Sigma2 = |t| := by
  have hR : 34 ≤ Rin := Rin_ge
  set ρ := √((y 0 - c) ^ 2 + y 1 ^ 2)
  have hρ_eq : sign * (ρ - R) = alphaP s + t * cos (psi s) := congrArg Prod.fst hprof
  have hz_eq : y 2 = betaP s + t * sin (psi s) := congrArg Prod.snd hprof
  have hsign2 : sign ^ 2 = 1 := by
    rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
  have hρ_pos : 0 < ρ := by
    rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · rcases le_or_gt L0 s with hge | hlt
      · rw [alphaP_of_ge hge, psi_of_ge hge, cos_pi_div_two] at hρ_eq
        have hRo : Rout = 6 * Rin := rfl; linarith [(abs_lt.1 hs).2, L0_pos]
      · rcases le_or_gt s (-L0) with hle | hgt
        · rw [alphaP_of_le hle, psi_of_le hle, cos_neg, cos_pi_div_two] at hρ_eq
          have hRo : Rout = 6 * Rin := rfl; linarith [(abs_lt.1 hs).1, L0_pos]
        · have := alphaP_add_t_cos_pos ⟨hgt, hlt⟩ ht.le
          have hRo : Rout = 6 * Rin := rfl; linarith
    · rcases le_or_gt L0 s with hge | hlt
      · rw [alphaP_of_ge hge, psi_of_ge hge, cos_pi_div_two] at hρ_eq; linarith
      · rcases le_or_gt s (-L0) with hle | hgt
        · rw [alphaP_of_le hle, psi_of_le hle, cos_neg, cos_pi_div_two] at hρ_eq; linarith
        · have hal := alphaP_le_L0 ⟨hgt.le, hlt.le⟩
          have hc1 : cos (psi s) ≤ 1 := cos_le_one _
          have hc0 := cos_psi_nonneg s
          have hRi : Rin = L0 + 10 := rfl; nlinarith [(abs_lt.1 ht).2]
    · rcases le_or_gt L0 s with hge | hlt
      · rw [alphaP_of_ge hge, psi_of_ge hge, cos_pi_div_two] at hρ_eq; linarith
      · rcases le_or_gt s (-L0) with hle | hgt
        · rw [alphaP_of_le hle, psi_of_le hle, cos_neg, cos_pi_div_two] at hρ_eq; linarith
        · have hal := alphaP_le_L0 ⟨hgt.le, hlt.le⟩
          have hc1 : cos (psi s) ≤ 1 := cos_le_one _
          have hc0 := cos_psi_nonneg s
          have hRi : Rin = L0 + 10 := rfl; nlinarith [(abs_lt.1 ht).2]
  apply le_antisymm
  · -- Construct witness `q ∈ Sigma2` with `dist y q = |t|`
    have hplate_mem : sign * (ρ - R) ≤ 0 → -10 < sign * (ρ - R) → (y 0, y 1) ∈ plateD := by
      intro hnp hgt
      have hρ2 : (y 0 - c) ^ 2 + y 1 ^ 2 = ρ ^ 2 := (sq_sqrt (by positivity)).symm
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp only [sub_zero, one_mul] at hρ2 hnp hgt
        have h1 : ρ ≤ Rout := by linarith
        have h2 : Rout - 10 < ρ := by linarith
        have hq0 : |y 0| ≤ ρ := abs_le.2 ⟨by nlinarith [sq_nonneg (y 1)], by nlinarith [sq_nonneg (y 1)]⟩
        refine ⟨by nlinarith, ?_, ?_⟩
        · have : (y 0 - Chole) ^ 2 + y 1 ^ 2 = ρ ^ 2 + Chole ^ 2 - 2 * Chole * y 0 := by linarith
          rw [this]; unfold Rout Chole at *; nlinarith [abs_le.1 hq0]
        · have : (y 0 + Chole) ^ 2 + y 1 ^ 2 = ρ ^ 2 + Chole ^ 2 + 2 * Chole * y 0 := by linarith
          rw [this]; unfold Rout Chole at *; nlinarith [abs_le.1 hq0]
      · have h1 : Rin ≤ ρ := by linarith
        have h2 : ρ < Rin + 10 := by linarith
        have hq0 : |y 0 - Chole| ≤ ρ := abs_le.2 ⟨by nlinarith [sq_nonneg (y 1)], by nlinarith [sq_nonneg (y 1)]⟩
        refine ⟨?_, by nlinarith, ?_⟩
        · have : y 0 ^ 2 + y 1 ^ 2 = ρ ^ 2 + Chole ^ 2 + 2 * Chole * (y 0 - Chole) := by linarith
          rw [this]; unfold Rout Chole at *; nlinarith [abs_le.1 hq0]
        · have : (y 0 + Chole) ^ 2 + y 1 ^ 2 = ρ ^ 2 + 4 * Chole ^ 2 + 4 * Chole * (y 0 - Chole) := by linarith
          rw [this]; unfold Chole at *; nlinarith [abs_le.1 hq0]
      · have h1 : Rin ≤ ρ := by linarith
        have h2 : ρ < Rin + 10 := by linarith
        have hq0 : |y 0 + Chole| ≤ ρ := abs_le.2 ⟨by nlinarith [sq_nonneg (y 1)], by nlinarith [sq_nonneg (y 1)]⟩
        have hρ2' : (y 0 + Chole) ^ 2 + y 1 ^ 2 = ρ ^ 2 := by simpa [sub_neg_eq_add] using hρ2
        refine ⟨?_, ?_, by nlinarith⟩
        · have : y 0 ^ 2 + y 1 ^ 2 = ρ ^ 2 + Chole ^ 2 - 2 * Chole * (y 0 + Chole) := by linarith
          rw [this]; unfold Rout Chole at *; nlinarith [abs_le.1 hq0]
        · have : (y 0 - Chole) ^ 2 + y 1 ^ 2 = ρ ^ 2 + 4 * Chole ^ 2 - 4 * Chole * (y 0 + Chole) := by linarith
          rw [this]; unfold Chole at *; nlinarith [abs_le.1 hq0]
    rcases le_or_gt L0 s with hge | hlt
    · rw [alphaP_of_ge hge, psi_of_ge hge, cos_pi_div_two] at hρ_eq
      rw [betaP_of_ge hge, psi_of_ge hge, sin_pi_div_two] at hz_eq
      let q : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![y 0, y 1, H0]
      have hqS : q ∈ Sigma2 := Or.inl (Or.inl (Or.inl (Or.inl
        ⟨hplate_mem (by linarith) (by linarith [(abs_lt.1 hs).2]), rfl⟩)))
      refine (infDist_le_dist_of_mem hqS).trans_eq ?_
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
      simp [q, hz_eq, sqrt_sq_eq_abs]
    · rcases le_or_gt s (-L0) with hle | hgt
      · rw [alphaP_of_le hle, psi_of_le hle, cos_neg, cos_pi_div_two] at hρ_eq
        rw [betaP_of_le hle, psi_of_le hle, sin_neg, sin_pi_div_two] at hz_eq
        let q : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![y 0, y 1, -H0]
        have hqS : q ∈ Sigma2 := Or.inl (Or.inl (Or.inl (Or.inr
          ⟨hplate_mem (by linarith) (by linarith [(abs_lt.1 hs).1]), rfl⟩)))
        refine (infDist_le_dist_of_mem hqS).trans_eq ?_
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
        simp [q, hz_eq, sqrt_sq_eq_abs]
      · -- `s ∈ (-L0, L0)`: radial projection onto rim!
        set r0 := R + sign * alphaP s
        have hr0 : 0 ≤ r0 := by
          rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
          · have := alphaP_pos ⟨hgt, hlt⟩; simp only [r0, Rout]; linarith
          · have := alphaP_le_L0 ⟨hgt.le, hlt.le⟩; simp only [r0, Rin]; linarith
          · have := alphaP_le_L0 ⟨hgt.le, hlt.le⟩; simp only [r0, Rin]; linarith
        let u0 := (y 0 - c) / ρ
        let u1 := y 1 / ρ
        have hu : u0 ^ 2 + u1 ^ 2 = 1 := by
          simp only [u0, u1]; field_simp [hρ_pos.ne']
          exact (sq_sqrt (by positivity)).symm
        let q : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![c + r0 * u0, r0 * u1, betaP s]
        have hρq : √((q 0 - c) ^ 2 + q 1 ^ 2) = r0 := by
          have : (q 0 - c) ^ 2 + q 1 ^ 2 = r0 ^ 2 := by
            simp only [q, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              add_sub_cancel_left]
            calc (r0 * u0) ^ 2 + (r0 * u1) ^ 2 = r0 ^ 2 * (u0 ^ 2 + u1 ^ 2) := by ring
              _ = r0 ^ 2 := by rw [hu, mul_one]
          rw [this, sqrt_sq hr0]
        have hqS : q ∈ Sigma2 := by
          rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact Or.inl (Or.inl (Or.inr ⟨s, ⟨hgt.le, hlt.le⟩, by simpa [r0] using hρq, rfl⟩))
          · exact Or.inl (Or.inr ⟨s, ⟨hgt.le, hlt.le⟩, by simpa [r0, sub_eq_add_neg] using hρq, rfl⟩)
          · exact Or.inr ⟨s, ⟨hgt.le, hlt.le⟩, by simpa [r0, sub_eq_add_neg] using hρq, rfl⟩
        refine (infDist_le_dist_of_mem hqS).trans_eq ?_
        have hdiff_ρ : ρ - r0 = sign * (t * cos (psi s)) := by
          have : sign * (ρ - r0) = t * cos (psi s) := by
            simp only [r0]
            calc sign * (ρ - (R + sign * alphaP s))
                = sign * (ρ - R) - sign ^ 2 * alphaP s := by ring
              _ = t * cos (psi s) := by rw [hρ_eq, hsign2]; ring
          calc ρ - r0 = sign ^ 2 * (ρ - r0) := by rw [hsign2, one_mul]
            _ = sign * (sign * (ρ - r0)) := by ring
            _ = sign * (t * cos (psi s)) := by rw [this]
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
        have hsum : dist (y 0) (q 0) ^ 2 + dist (y 1) (q 1) ^ 2 + dist (y 2) (q 2) ^ 2 = t ^ 2 := by
          have hy0 : y 0 - c = ρ * u0 := (mul_div_cancel₀ _ hρ_pos.ne').symm
          have hy1 : y 1 = ρ * u1 := (mul_div_cancel₀ _ hρ_pos.ne').symm
          simp only [q, Real.dist_eq, sq_abs, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          have h0q : y 0 - (c + r0 * u0) = (ρ - r0) * u0 := by linarith
          have h1q : y 1 - r0 * u1 = (ρ - r0) * u1 := by linarith
          have h2q : y 2 - betaP s = t * sin (psi s) := by linarith
          rw [h0q, h1q, h2q]
          calc ((ρ - r0) * u0) ^ 2 + ((ρ - r0) * u1) ^ 2 + (t * sin (psi s)) ^ 2
              = (ρ - r0) ^ 2 * (u0 ^ 2 + u1 ^ 2) + (t * sin (psi s)) ^ 2 := by ring
            _ = sign ^ 2 * (t * cos (psi s)) ^ 2 + (t * sin (psi s)) ^ 2 := by
                rw [hu, mul_one, hdiff_ρ]; ring
            _ = t ^ 2 * (cos (psi s) ^ 2 + sin (psi s) ^ 2) := by rw [hsign2]; ring
            _ = t ^ 2 := by rw [cos_sq_add_sin_sq, mul_one]
        rw [hsum, sqrt_sq_eq_abs]
  · -- Lower bound: `∀ q ∈ Sigma2, |t| ≤ dist y q` using `sqDist2_profOut_ge`!
    refine (le_infDist isConnected_Sigma2.nonempty).2 fun q hq => ?_
    set ρq := √((q 0 - c) ^ 2 + q 1 ^ 2)
    have hrad_le : (sign * (ρ - R) - sign * (ρq - R)) ^ 2 + (y 2 - q 2) ^ 2 ≤ dist y q ^ 2 := by
      have h1 : |ρ - ρq| ≤ √(((y 0 - c) - (q 0 - c)) ^ 2 + (y 1 - q 1) ^ 2) :=
        sqrt_sub_sqrt_le_sqrt2
      have h1sq : (ρ - ρq) ^ 2 ≤ (y 0 - q 0) ^ 2 + (y 1 - q 1) ^ 2 := by
        calc (ρ - ρq) ^ 2 = |ρ - ρq| ^ 2 := (sq_abs _).symm
          _ ≤ (√(((y 0 - c) - (q 0 - c)) ^ 2 + (y 1 - q 1) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = (y 0 - q 0) ^ 2 + (y 1 - q 1) ^ 2 := by
            rw [sq_sqrt (by positivity)]; ring
      have hs_eq : (sign * (ρ - R) - sign * (ρq - R)) ^ 2 = (ρ - ρq) ^ 2 := by
        calc _ = sign ^ 2 * (ρ - ρq) ^ 2 := by ring
          _ = (ρ - ρq) ^ 2 := by rw [hsign2, one_mul]
      have hd2 : dist y q ^ 2 = (y 0 - q 0) ^ 2 + (y 1 - q 1) ^ 2 + (y 2 - q 2) ^ 2 := by
        rw [EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Fin.sum_univ_three]
        simp [Real.dist_eq, sq_abs]
      linarith
    have hfrom_curve : ∀ s' : ℝ, sign * (ρq - R) = alphaP s' → q 2 = betaP s' → |t| ≤ dist y q := by
      intro s' h1 h2
      have hge := (sqDist2_profOut_ge (s := s) (s' := s') ht).1
      rw [← hprof] at hge
      simp only [sqDist2, ← h1, ← h2] at hge
      have : t ^ 2 ≤ dist y q ^ 2 := le_trans hge hrad_le
      exact le_of_sq_le_sq (by rwa [sq_abs]) dist_nonneg
    have hplate_sign : (q 0, q 1) ∈ plateD → sign * (ρq - R) ≤ 0 := by
      intro hqp
      have hρq_nn : 0 ≤ ρq := sqrt_nonneg _
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hRo : 0 ≤ Rout := by unfold Rout; linarith
        have : ρq ≤ Rout := by
          rw [← sqrt_sq hRo]; exact sqrt_le_sqrt (by simpa using hqp.1)
        linarith
      · have : Rin ≤ ρq := by
          rw [← sqrt_sq (by linarith : 0 ≤ Rin)]; exact sqrt_le_sqrt hqp.2.1
        linarith
      · have : Rin ≤ ρq := by
          rw [← sqrt_sq (by linarith : 0 ≤ Rin)]; exact sqrt_le_sqrt (by simpa [sub_neg_eq_add] using hqp.2.2)
        linarith
    -- Check `sign * (ρ - R) > -10`
    have hρ_lower : -10 < sign * (ρ - R) := by
      rcases le_or_gt L0 s with hge | hlt
      · rw [alphaP_of_ge hge, psi_of_ge hge, cos_pi_div_two] at hρ_eq
        linarith [(abs_lt.1 hs).2]
      · rcases le_or_gt s (-L0) with hle | hgt
        · rw [alphaP_of_le hle, psi_of_le hle, cos_neg, cos_pi_div_two] at hρ_eq
          linarith [(abs_lt.1 hs).1]
        · linarith [alphaP_add_t_cos_pos ⟨hgt, hlt⟩ ht.le]
    have hfar : 3 ≤ |ρ - ρq| → |t| ≤ dist y q := by
      intro hf
      have h1 : (3 : ℝ) ^ 2 ≤ (ρ - ρq) ^ 2 := by
        calc (3 : ℝ) ^ 2 ≤ |ρ - ρq| ^ 2 := pow_le_pow_left₀ (by norm_num) hf 2
          _ = (ρ - ρq) ^ 2 := sq_abs _
      have hs_eq : (sign * (ρ - R) - sign * (ρq - R)) ^ 2 = (ρ - ρq) ^ 2 := by
        calc _ = sign ^ 2 * (ρ - ρq) ^ 2 := by ring
          _ = _ := by rw [hsign2, one_mul]
      have ht9 : |t| ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht.le 2
      have hsq_le : |t| ^ 2 ≤ dist y q ^ 2 := by
        calc |t| ^ 2 ≤ (3 : ℝ) ^ 2 := ht9
          _ ≤ (ρ - ρq) ^ 2 := h1
          _ = (sign * (ρ - R) - sign * (ρq - R)) ^ 2 := hs_eq.symm
          _ ≤ (sign * (ρ - R) - sign * (ρq - R)) ^ 2 + (y 2 - q 2) ^ 2 :=
              le_add_of_nonneg_right (sq_nonneg _)
          _ ≤ dist y q ^ 2 := hrad_le
      exact le_of_sq_le_sq hsq_le dist_nonneg
    rcases hq with (((hq | hq) | hq) | hq) | hq
    · -- `q ∈ plateTop`
      have hnp := hplate_sign hq.1
      exact hfrom_curve (L0 - sign * (ρq - R))
        (by rw [alphaP_of_ge (by linarith)]; ring)
        (by rw [hq.2, betaP_of_ge (by linarith)])
    · -- `q ∈ plateBot`
      have hnp := hplate_sign hq.1
      exact hfrom_curve (-L0 + sign * (ρq - R))
        (by rw [alphaP_of_le (by linarith)]; ring)
        (by rw [hq.2, betaP_of_le (by linarith)])
    · -- `q ∈ rimOut`
      obtain ⟨s', hs', hρ', hz'⟩ := hq
      have hal0 : 0 ≤ alphaP s' := alphaP_nonneg_of_mem_Icc hs'
      have hCp : 0 < Chole := by unfold Chole; linarith
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hfrom_curve s' (by dsimp only [ρq]; rw [sub_zero, hρ']; ring) hz'
      · exact hfar (rim_out_to_hole_ge_three (q 0) (q 1) (alphaP s') ρ Chole hal0
          (abs_of_pos hCp) hρ' (by linarith [hρ_lower]))
      · exact hfar (rim_out_to_hole_ge_three (q 0) (q 1) (alphaP s') ρ (-Chole) hal0
          (by rw [abs_neg]; exact abs_of_pos hCp) hρ' (by linarith [hρ_lower]))
    · -- `q ∈ rimHole Chole`
      obtain ⟨s', hs', hρ', hz'⟩ := hq
      have hal0 : 0 ≤ alphaP s' := alphaP_nonneg_of_mem_Icc hs'
      have hCabs : |Chole| = Chole := abs_of_pos (by unfold Chole; linarith)
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · apply hfar
        have hh := rim_hole_to_out_ge_three (q 0) (q 1) (alphaP s') ρ Chole hal0 hCabs hρ'
          (by linarith [hρ_lower])
        have heq_ρq : √((q 0) ^ 2 + (q 1) ^ 2) = ρq := by dsimp only [ρq]; rw [sub_zero]
        rwa [heq_ρq] at hh
      · exact hfrom_curve s' (by dsimp only [ρq]; rw [hρ']; ring) hz'
      · apply hfar
        exact rim_hole_to_other_hole_ge_three (q 0) (q 1) (alphaP s') ρ Chole hal0 hCabs hρ'
          (by linarith [hρ_lower])
    · -- `q ∈ rimHole (-Chole)`
      obtain ⟨s', hs', hρ', hz'⟩ := hq
      have hal0 : 0 ≤ alphaP s' := alphaP_nonneg_of_mem_Icc hs'
      have hCabs : |-Chole| = Chole := by
        rw [abs_neg]; exact abs_of_pos (by unfold Chole; linarith)
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · apply hfar
        have hρ0 : Rout - 10 < ρ := by linarith [hρ_lower]
        have hh := rim_hole_to_out_ge_three (q 0) (q 1) (alphaP s') ρ (-Chole) hal0 hCabs hρ' hρ0
        have heq_ρq : √((q 0) ^ 2 + (q 1) ^ 2) = ρq := by dsimp only [ρq]; rw [sub_zero]
        rwa [heq_ρq] at hh
      · apply hfar
        have hρ0 : ρ < Rin + 10 := by linarith [hρ_lower]
        have hh := rim_hole_to_other_hole_ge_three (q 0) (q 1) (alphaP s') ρ (-Chole)
          hal0 hCabs hρ' hρ0
        have heq_ρq : √((q 0 - -(-Chole)) ^ 2 + (q 1) ^ 2) = ρq := by dsimp only [ρq]; rw [neg_neg]
        rwa [heq_ρq] at hh
      · exact hfrom_curve s' (by dsimp only [ρq]; rw [hρ']; ring) hz'

/-- Existence of `(s, t)` with `p = profOut (s, t)` whenever `sqDist2 p (alphaP s', betaP s') < 9`. -/
lemma exists_profOut_of_sqDist2_lt {p : ℝ × ℝ} {s' u : ℝ} (hu : 0 < u) (hu3 : u ≤ 3)
    (hlt : sqDist2 p (alphaP s', betaP s') < u ^ 2) :
    ∃ s t : ℝ, |t| < u ∧ p = profOut (s, t) := by
  let f : ℝ → ℝ := fun v => sqDist2 p (alphaP v, betaP v)
  have hfc : Continuous f :=
    ((continuous_const.sub contDiff_alphaP.continuous).pow 2).add
      ((continuous_const.sub contDiff_betaP.continuous).pow 2)
  set M := L0 + |p.1| + |s'| + 4
  obtain ⟨v, _, hv_min⟩ := (isCompact_Icc (a := -M) (b := M)).exists_isMinOn
    ⟨0, by linarith [L0_pos, abs_nonneg p.1, abs_nonneg s'],
        by linarith [L0_pos, abs_nonneg p.1, abs_nonneg s']⟩ hfc.continuousOn
  have hs'_in : s' ∈ Icc (-M) M :=
    ⟨by linarith [L0_pos, abs_nonneg p.1, neg_abs_le s'],
     by linarith [L0_pos, abs_nonneg p.1, le_abs_self s']⟩
  have hfv_lt : f v < u ^ 2 := lt_of_le_of_lt (hv_min hs'_in) hlt
  have hglob : ∀ w : ℝ, f v ≤ f w := fun w => by
    by_cases hw : w ∈ Icc (-M) M
    · exact hv_min hw
    · simp only [mem_Icc, not_and_or, not_le] at hw
      have hfw : 9 < f w := by
        rcases hw with h1 | h2
        · have hal := alphaP_of_le (s := w) (by linarith [abs_nonneg p.1, abs_nonneg s'])
          unfold f sqDist2; rw [hal]; nlinarith [neg_abs_le p.1, abs_nonneg s', sq_nonneg (p.2 - betaP w)]
        · have hal := alphaP_of_ge (s := w) (by linarith [abs_nonneg p.1, abs_nonneg s'])
          unfold f sqDist2; rw [hal]; nlinarith [neg_abs_le p.1, abs_nonneg s', sq_nonneg (p.2 - betaP w)]
      nlinarith
  have hfd : HasDerivAt f
      (2 * (p.1 - alphaP v) * sin (psi v) - 2 * (p.2 - betaP v) * cos (psi v)) v := by
    refine ((((hasDerivAt_alphaP v).const_sub p.1).pow 2).add
      (((hasDerivAt_betaP v).const_sub p.2).pow 2)).congr_deriv (by norm_num; ring)
  have hcrit : deriv f v = 0 := IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall hglob)
  rw [hfd.deriv] at hcrit
  set t := (p.1 - alphaP v) * cos (psi v) + (p.2 - betaP v) * sin (psi v)
  have hcs := cos_sq_add_sin_sq (psi v)
  have hdx : p.1 - alphaP v = t * cos (psi v) := by
    calc p.1 - alphaP v = (p.1 - alphaP v) * (cos (psi v) ^ 2 + sin (psi v) ^ 2) := by rw [hcs, mul_one]
      _ = t * cos (psi v) + sin (psi v) * ((p.1 - alphaP v) * sin (psi v) - (p.2 - betaP v) * cos (psi v)) := by
          simp only [t]; ring
      _ = t * cos (psi v) := by
          rw [show (p.1 - alphaP v) * sin (psi v) - (p.2 - betaP v) * cos (psi v) = 0 by linarith, mul_zero, add_zero]
  have hdy : p.2 - betaP v = t * sin (psi v) := by
    calc p.2 - betaP v = (p.2 - betaP v) * (cos (psi v) ^ 2 + sin (psi v) ^ 2) := by rw [hcs, mul_one]
      _ = t * sin (psi v) - cos (psi v) * ((p.1 - alphaP v) * sin (psi v) - (p.2 - betaP v) * cos (psi v)) := by
          simp only [t]; ring
      _ = t * sin (psi v) := by
          rw [show (p.1 - alphaP v) * sin (psi v) - (p.2 - betaP v) * cos (psi v) = 0 by linarith, mul_zero, sub_zero]
  have hp : p = profOut (v, t) := by ext <;> simp only [profOut] <;> linarith
  have ht2 : t ^ 2 < u ^ 2 := by
    have : f v = t ^ 2 := by change sqDist2 p _ = _; rw [hp, sqDist2_profOut_self]
    linarith
  exact ⟨v, t, abs_lt.2 ⟨by nlinarith, by nlinarith⟩, hp⟩

/-- Converse on the 3 rim zones: if `infDist y Sigma2 < u ≤ 3` and `0 ≤ sign * (ρ_c(y) - R)`, then
`(sign * (ρ_c(y) - R), y 2) = profOut (s, t)` for some `s ∈ Icc (-L0) L0` (and `s ∈ Ioo (-L0) L0`
when `0 < sign * (ρ_c(y) - R)`) and `|t| < u`. -/
lemma exists_profOut_of_infDist_Sigma2_lt {c R sign : ℝ}
    (hcase : (c = 0 ∧ R = Rout ∧ sign = 1) ∨
      (c = Chole ∧ R = Rin ∧ sign = -1) ∨ (c = -Chole ∧ R = Rin ∧ sign = -1))
    {y : Euclidean 3} {u : ℝ} (hu : 0 < u) (hu3 : u ≤ 3)
    (hzone : 0 ≤ sign * (√((y 0 - c) ^ 2 + y 1 ^ 2) - R))
    (hd : infDist y Sigma2 < u) :
    ∃ s ∈ Icc (-L0) L0, ∃ t : ℝ, |t| < u ∧
      (sign * (√((y 0 - c) ^ 2 + y 1 ^ 2) - R), y 2) = profOut (s, t) := by
  have hR : 34 ≤ Rin := Rin_ge
  have hsign2 : sign ^ 2 = 1 := by
    rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
  obtain ⟨q, hqS, hdist_eq⟩ := isCompact_Sigma2.exists_infDist_eq_dist isConnected_Sigma2.nonempty y
  have hlt : dist y q < u := hdist_eq ▸ hd
  set ρ := √((y 0 - c) ^ 2 + y 1 ^ 2)
  set ρq := √((q 0 - c) ^ 2 + q 1 ^ 2)
  have hrad_lt : sqDist2 (sign * (ρ - R), y 2) (sign * (ρq - R), q 2) < u ^ 2 := by
    have h1 : |ρ - ρq| ≤ √(((y 0 - c) - (q 0 - c)) ^ 2 + (y 1 - q 1) ^ 2) := sqrt_sub_sqrt_le_sqrt2
    have h1sq : (ρ - ρq) ^ 2 ≤ (y 0 - q 0) ^ 2 + (y 1 - q 1) ^ 2 := by
      calc (ρ - ρq) ^ 2 = |ρ - ρq| ^ 2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (y 0 - q 0) ^ 2 + (y 1 - q 1) ^ 2 := by rw [sq_sqrt (by positivity)]; ring
    have hs_eq : (sign * (ρ - R) - sign * (ρq - R)) ^ 2 = (ρ - ρq) ^ 2 := by
      calc _ = sign ^ 2 * (ρ - ρq) ^ 2 := by ring
        _ = _ := by rw [hsign2, one_mul]
    have hd2 : dist y q ^ 2 = (y 0 - q 0) ^ 2 + (y 1 - q 1) ^ 2 + (y 2 - q 2) ^ 2 := by
      rw [EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three]
      simp [Real.dist_eq, sq_abs]
    have hdu : dist y q ^ 2 < u ^ 2 := sq_lt_sq' (by linarith [dist_nonneg (x := y) (y := q)]) hlt
    simp only [sqDist2]; linarith
  -- Find `s'` with `(sign * (ρq - R), q 2) = (alphaP s', betaP s')` (ruling out distant rims!)
  have hex_s' : ∃ s' : ℝ, sign * (ρq - R) = alphaP s' ∧ q 2 = betaP s' := by
    have hdiff_lt : |ρ - ρq| < 3 := by
      have : (ρ - ρq) ^ 2 < 9 := by
        have hs_eq : (sign * (ρ - R) - sign * (ρq - R)) ^ 2 = (ρ - ρq) ^ 2 := by
          calc _ = sign ^ 2 * (ρ - ρq) ^ 2 := by ring
            _ = _ := by rw [hsign2, one_mul]
        simp only [sqDist2] at hrad_lt
        nlinarith [sq_nonneg (y 2 - q 2)]
      exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    have hplate_sign : (q 0, q 1) ∈ plateD → sign * (ρq - R) ≤ 0 := by
      intro hqp
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hRo0 : 0 ≤ Rout := by simp only [Rout]; linarith
        have : ρq ≤ Rout := by rw [← sqrt_sq hRo0]; exact sqrt_le_sqrt (by simpa using hqp.1)
        linarith
      · have hRi0 : 0 ≤ Rin := by linarith
        have : Rin ≤ ρq := by rw [← sqrt_sq hRi0]; exact sqrt_le_sqrt hqp.2.1
        linarith
      · have hRi0 : 0 ≤ Rin := by linarith
        have : Rin ≤ ρq := by rw [← sqrt_sq hRi0]; exact sqrt_le_sqrt (by simpa [sub_neg_eq_add] using hqp.2.2)
        linarith
    have hal_nn : ∀ s', s' ∈ Icc (-L0) L0 → 0 ≤ alphaP s' := fun s' hs' => by
      rcases eq_or_lt_of_le hs'.1 with rfl | h1
      · simp [alphaP_of_le le_rfl]
      · rcases eq_or_lt_of_le hs'.2 with rfl | h2
        · simp [alphaP_of_ge le_rfl]
        · exact (alphaP_pos ⟨h1, h2⟩).le
    rcases hqS with (((hq | hq) | hq) | hq) | hq
    · have hnp := hplate_sign hq.1
      exact ⟨L0 - sign * (ρq - R), by rw [alphaP_of_ge (by linarith)]; ring,
        by rw [hq.2, betaP_of_ge (by linarith)]⟩
    · have hnp := hplate_sign hq.1
      exact ⟨-L0 + sign * (ρq - R), by rw [alphaP_of_le (by linarith)]; ring,
        by rw [hq.2, betaP_of_le (by linarith)]⟩
    · obtain ⟨s', hs', hρ', hz'⟩ := hq
      have _ := hal_nn s' hs'
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨s', by simp [ρq, hρ'], hz'⟩
      · exfalso
        have htri := sqrt_sub_sqrt_le_sqrt2 (a₁ := q 0) (a₂ := q 1) (b₁ := q 0 - Chole) (b₂ := q 1)
        have hsub : √((q 0 - (q 0 - Chole)) ^ 2 + (q 1 - q 1) ^ 2) = Chole := by
          simp [sqrt_sq (by unfold Chole; linarith : 0 ≤ Chole)]
        have hrc : Rout = 6 * Rin ∧ Chole = 3 * Rin := ⟨rfl, rfl⟩
        have h1 := (abs_le.1 htri).2; have h2 := (abs_lt.1 hdiff_lt).1
        rw [hsub, hρ'] at h1; linarith [hrc.1, hrc.2]
      · exfalso
        have htri := sqrt_sub_sqrt_le_sqrt2 (a₁ := q 0) (a₂ := q 1) (b₁ := q 0 - -Chole) (b₂ := q 1)
        have hsub : √((q 0 - (q 0 - -Chole)) ^ 2 + (q 1 - q 1) ^ 2) = Chole := by
          ring_nf; simp [sqrt_sq (by unfold Chole; linarith : 0 ≤ Chole)]
        have hrc : Rout = 6 * Rin ∧ Chole = 3 * Rin := ⟨rfl, rfl⟩
        have h1 := (abs_le.1 htri).2; have h2 := (abs_lt.1 hdiff_lt).1
        rw [hsub, hρ'] at h1; linarith [hrc.1, hrc.2]
    · obtain ⟨s', hs', hρ', hz'⟩ := hq
      have _ := hal_nn s' hs'
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exfalso
        have htri := sqrt_sub_sqrt_le_sqrt2 (a₁ := q 0 - 0) (a₂ := q 1) (b₁ := q 0 - Chole) (b₂ := q 1)
        have hsub : √(((q 0 - 0) - (q 0 - Chole)) ^ 2 + (q 1 - q 1) ^ 2) = Chole := by
          ring_nf; simp [sqrt_sq (by unfold Chole; linarith : 0 ≤ Chole)]
        have hrc : Rout = 6 * Rin ∧ Chole = 3 * Rin := ⟨rfl, rfl⟩
        have h1 := (abs_le.1 htri).2; have h2 := (abs_lt.1 hdiff_lt).2
        rw [hsub, hρ'] at h1; linarith [hrc.1, hrc.2]
      · exact ⟨s', by simp [ρq, hρ'], hz'⟩
      · exfalso
        have htri := sqrt_sub_sqrt_le_sqrt2 (a₁ := -2 * Chole) (a₂ := 0) (b₁ := q 0 - Chole) (b₂ := q 1)
        have h1 : √((-2 * Chole) ^ 2 + 0 ^ 2) = 2 * Chole := by
          rw [show (-2 * Chole) ^ 2 = (2 * Chole) ^ 2 by ring]
          simp [sqrt_sq (by unfold Chole; linarith : 0 ≤ 2 * Chole)]
        have h2 : √((-2 * Chole - (q 0 - Chole)) ^ 2 + (0 - q 1) ^ 2) = ρq := by
          dsimp only [ρq]; congr 1; ring
        have hrc : Chole = 3 * Rin := rfl
        have h3 := (abs_le.1 htri).2; have h4 := (abs_lt.1 hdiff_lt).1
        rw [h1, h2, hρ'] at h3; linarith
    · obtain ⟨s', hs', hρ', hz'⟩ := hq
      have _ := hal_nn s' hs'
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exfalso
        have htri := sqrt_sub_sqrt_le_sqrt2 (a₁ := q 0 - 0) (a₂ := q 1) (b₁ := q 0 - -Chole) (b₂ := q 1)
        have hsub : √(((q 0 - 0) - (q 0 - -Chole)) ^ 2 + (q 1 - q 1) ^ 2) = Chole := by
          ring_nf; simp [sqrt_sq (by unfold Chole; linarith : 0 ≤ Chole)]
        have hrc : Rout = 6 * Rin ∧ Chole = 3 * Rin := ⟨rfl, rfl⟩
        have h1 := (abs_le.1 htri).2; have h2 := (abs_lt.1 hdiff_lt).2
        rw [hsub, hρ'] at h1; linarith [hrc.1, hrc.2]
      · exfalso
        have htri := sqrt_sub_sqrt_le_sqrt2 (a₁ := 2 * Chole) (a₂ := 0) (b₁ := q 0 - -Chole) (b₂ := q 1)
        have h1 : √((2 * Chole) ^ 2 + 0 ^ 2) = 2 * Chole := by
          simp [sqrt_sq (by unfold Chole; linarith : 0 ≤ 2 * Chole)]
        have h2 : √((2 * Chole - (q 0 - -Chole)) ^ 2 + (0 - q 1) ^ 2) = ρq := by
          dsimp only [ρq]; congr 1; ring
        have hrc : Chole = 3 * Rin := rfl
        have h3 := (abs_le.1 htri).2; have h4 := (abs_lt.1 hdiff_lt).1
        rw [h1, h2, hρ'] at h3; linarith
      · exact ⟨s', by simp [ρq, hρ'], hz'⟩
  obtain ⟨s', hs'1, hs'2⟩ := hex_s'
  rw [hs'1, hs'2] at hrad_lt
  obtain ⟨s, t, htu, hprof⟩ := exists_profOut_of_sqDist2_lt hu hu3 hrad_lt
  have hs_mem : s ∈ Icc (-L0) L0 := by
    have hfst := congrArg Prod.fst hprof
    simp only [profOut] at hfst
    refine ⟨?_, ?_⟩
    · by_contra h; rw [not_le] at h
      rw [alphaP_of_le h.le, psi_of_le h.le, cos_neg, cos_pi_div_two] at hfst; linarith
    · by_contra h; rw [not_le] at h
      rw [alphaP_of_ge h.le, psi_of_ge h.le, cos_pi_div_two] at hfst; linarith
  exact ⟨s, hs_mem, t, htu, hprof⟩

/-- Exact distance on the flat plate interior: for `(y 0, y 1) ∈ plateD`,
`infDist y Sigma2 = min |y 2 - H0| |y 2 + H0|` whenever `infDist y Sigma2 < 3`. -/
lemma infDist_Sigma2_on_plateD {y : Euclidean 3} (hy : (y 0, y 1) ∈ plateD)
    (hd : infDist y Sigma2 < 3) :
    infDist y Sigma2 = min |y 2 - H0| |y 2 + H0| := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · let q : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![y 0, y 1, H0]
      have hq : q ∈ Sigma2 := Or.inl (Or.inl (Or.inl (Or.inl ⟨hy, rfl⟩)))
      refine (infDist_le_dist_of_mem hq).trans_eq ?_
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]; simp [q, Real.dist_eq, sqrt_sq_eq_abs]
    · let q : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![y 0, y 1, -H0]
      have hq : q ∈ Sigma2 := Or.inl (Or.inl (Or.inl (Or.inr ⟨hy, rfl⟩)))
      refine (infDist_le_dist_of_mem hq).trans_eq ?_
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
      simp [q, Real.dist_eq, sub_neg_eq_add, sqrt_sq_eq_abs]
  · obtain ⟨q, hqS, hdeq⟩ := isCompact_Sigma2.exists_infDist_eq_dist isConnected_Sigma2.nonempty y
    rw [hdeq]
    have hlt3 : dist y q < 3 := hdeq ▸ hd
    have hz_le : |y 2 - q 2| ≤ dist y q := by
      rw [← Real.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three]
      exact le_sqrt_of_sq_le (by linarith [sq_nonneg (dist (y 0) (q 0)), sq_nonneg (dist (y 1) (q 1))])
    -- Auxiliary for the 3 rim cases: if `q` is on rim `(c, R, sign)` and `sign * (ρ_c(y) - R) ≤ 0`,
    -- `exists_profOut_of_sqDist2_lt` gives `(sign*(ρ_c(y)-R), y 2) = profOut (s, t)` with `|t| ≤ dist y q < 3`,
    -- and `sign*(ρ_c(y)-R) ≤ 0` forces `s ≥ L0` (`y 2 = H0 + t`) or `s ≤ -L0` (`y 2 = -H0 - t`)!
    have hrim_case : ∀ c R sign s' : ℝ, sign ^ 2 = 1 →
        sign * (√((y 0 - c) ^ 2 + y 1 ^ 2) - R) ≤ 0 →
        √((q 0 - c) ^ 2 + q 1 ^ 2) = R + sign * alphaP s' → q 2 = betaP s' →
        min |y 2 - H0| |y 2 + H0| ≤ dist y q := by
      intro c R sign s' hs2 hnp hρ' hz'
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      set u := min 3 (dist y q + ε)
      have hu_pos : 0 < u := lt_min (by norm_num) (by linarith [dist_nonneg (x := y) (y := q)])
      have hdu : dist y q < u := lt_min hlt3 (by linarith)
      set ρ := √((y 0 - c) ^ 2 + y 1 ^ 2)
      have hsq : sqDist2 (sign * (ρ - R), y 2) (alphaP s', betaP s') < u ^ 2 := by
        have h1 := sqrt_sub_sqrt_le_sqrt2 (a₁ := y 0 - c) (a₂ := y 1) (b₁ := q 0 - c) (b₂ := q 1)
        have h1s : (ρ - (R + sign * alphaP s')) ^ 2 ≤ (y 0 - q 0) ^ 2 + (y 1 - q 1) ^ 2 := by
          rw [← hρ']
          calc _ = |ρ - √((q 0 - c) ^ 2 + q 1 ^ 2)| ^ 2 := (sq_abs _).symm
            _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = _ := by rw [sq_sqrt (by positivity)]; ring
        have hse : (sign * (ρ - R) - alphaP s') ^ 2 = (ρ - (R + sign * alphaP s')) ^ 2 := by
          calc (sign * (ρ - R) - alphaP s') ^ 2
              = (sign * (ρ - R) - sign ^ 2 * alphaP s') ^ 2 := by rw [hs2, one_mul]
            _ = sign ^ 2 * (ρ - (R + sign * alphaP s')) ^ 2 := by ring
            _ = (ρ - (R + sign * alphaP s')) ^ 2 := by rw [hs2, one_mul]
        have hd2 : dist y q ^ 2 = (y 0 - q 0) ^ 2 + (y 1 - q 1) ^ 2 + (y 2 - q 2) ^ 2 := by
          rw [EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Fin.sum_univ_three]; simp [Real.dist_eq, sq_abs]
        have : dist y q ^ 2 < u ^ 2 := sq_lt_sq' (by linarith [dist_nonneg (x := y) (y := q)]) hdu
        simp only [sqDist2, hz'] at *; linarith
      obtain ⟨s, t, htu, hprof⟩ := exists_profOut_of_sqDist2_lt hu_pos (min_le_left _ _) hsq
      have htu' : |t| < dist y q + ε := lt_of_lt_of_le htu (min_le_right _ _)
      have ht3 : |t| < 3 := lt_of_lt_of_le htu (min_le_left _ _)
      have hnot : s ∉ Ioo (-L0) L0 := fun hs_in =>
        not_lt.2 hnp (by have hf := congrArg Prod.fst hprof; dsimp only at hf; rw [hf]; exact alphaP_add_t_cos_pos hs_in ht3.le)
      have hz2 := congrArg Prod.snd hprof
      simp only [profOut] at hz2
      simp only [mem_Ioo, not_and_or, not_lt] at hnot
      rcases hnot with hle | hge
      · rw [betaP_of_le hle, psi_of_le hle, sin_neg, sin_pi_div_two] at hz2
        have : |y 2 + H0| = |t| := by rw [show y 2 + H0 = -t by linarith, abs_neg]
        exact lt_of_le_of_lt (min_le_right _ _) (this ▸ htu')
      · rw [betaP_of_ge hge, psi_of_ge hge, sin_pi_div_two] at hz2
        have : |y 2 - H0| = |t| := by rw [show y 2 - H0 = t by linarith]
        exact lt_of_le_of_lt (min_le_left _ _) (this ▸ htu')
    have hR : 34 ≤ Rin := Rin_ge
    rcases hqS with (((hq | hq) | ⟨s', _, hρ', hz'⟩) | ⟨s', _, hρ', hz'⟩) | ⟨s', _, hρ', hz'⟩
    · rw [hq.2] at hz_le; exact le_trans (min_le_left _ _) hz_le
    · rw [hq.2, sub_neg_eq_add] at hz_le; exact le_trans (min_le_right _ _) hz_le
    · refine hrim_case 0 Rout 1 s' (by norm_num) ?_ (by simpa using hρ') hz'
      have hRo0 : 0 ≤ Rout := by unfold Rout; linarith
      have : √(y 0 ^ 2 + y 1 ^ 2) ≤ Rout := by rw [← sqrt_sq hRo0]; exact sqrt_le_sqrt hy.1
      simpa using sub_nonpos.2 this
    · refine hrim_case Chole Rin (-1) s' (by norm_num) ?_ (by simpa [sub_eq_add_neg] using hρ') hz'
      have hRi0 : 0 ≤ Rin := by linarith
      have : Rin ≤ √((y 0 - Chole) ^ 2 + y 1 ^ 2) := by rw [← sqrt_sq hRi0]; exact sqrt_le_sqrt hy.2.1
      linarith
    · refine hrim_case (-Chole) Rin (-1) s' (by norm_num) ?_ (by simpa [sub_eq_add_neg] using hρ') hz'
      have hRi0 : 0 ≤ Rin := by linarith
      have : Rin ≤ √((y 0 - -Chole) ^ 2 + y 1 ^ 2) := by
        rw [← sqrt_sq hRi0]; exact sqrt_le_sqrt (by simpa [sub_neg_eq_add] using hy.2.2)
      linarith

lemma proj3_contDiff : ContDiff ℝ ∞ (fun x : Euclidean 4 => (equiv31.symm x).1) :=
  contDiff_fst.comp equiv31.symm.contDiff

/-- Piece 1: `M₁ = {x ∈ ℝ⁴ | infDist (x₀, x₁, x₂) Σ₂ ^ 2 + x₃ ^ 2 = 1}`. -/
def M1 : Set (Euclidean 4) :=
  {x | infDist (equiv31.symm x).1 Sigma2 ^ 2 + x 3 ^ 2 = 1}

lemma isCompact_M1 : IsCompact M1 := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hc : Continuous (fun x : Euclidean 4 => infDist (equiv31.symm x).1 Sigma2 ^ 2 + x 3 ^ 2) :=
      ((continuous_infDist_pt Sigma2).comp proj3_contDiff.continuous |>.pow 2).add
        (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3) |> fun _ =>
      (((continuous_infDist_pt Sigma2).comp proj3_contDiff.continuous).pow 2).add
        ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3).pow 2)
    exact isClosed_eq hc continuous_const
  · obtain ⟨B, hB⟩ := isCompact_Sigma2.isBounded.subset_ball 0
    have hBp : 0 < max B 1 := lt_max_of_lt_right one_pos
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max B 1 + 4, fun x (hx : infDist (equiv31.symm x).1 Sigma2 ^ 2 + x 3 ^ 2 = 1) => ?_⟩
    obtain ⟨q, hqS, hdeq⟩ := isCompact_Sigma2.exists_infDist_eq_dist isConnected_Sigma2.nonempty
      (equiv31.symm x).1
    have hd1 : dist (equiv31.symm x).1 q ≤ 1 := by
      rw [← hdeq]; exact abs_le.1 (by
        have : infDist (equiv31.symm x).1 Sigma2 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (x 3)]
        simpa using sq_le_sq.1 this) |>.2
    have hqn : ‖q‖ < max B 1 := lt_of_lt_of_le (mem_ball_zero_iff.1 (hB hqS)) (le_max_left _ _)
    have hp3 : ‖(equiv31.symm x).1‖ ≤ max B 1 + 1 := by
      have := norm_le_norm_add_norm_sub' (equiv31.symm x).1 q
      rw [← dist_eq_norm] at this; linarith
    have hx3 : |x 3| ≤ 1 := abs_le.2 ⟨by nlinarith [sq_nonneg (infDist (equiv31.symm x).1 Sigma2)],
      by nlinarith [sq_nonneg (infDist (equiv31.symm x).1 Sigma2)]⟩
    have hnorm4 : ‖x‖ ^ 2 = ‖(equiv31.symm x).1‖ ^ 2 + x 3 ^ 2 := by
      rw [EuclideanSpace.norm_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        EuclideanSpace.norm_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_four, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]; rfl
    exact le_of_sq_le_sq (by nlinarith [norm_nonneg (equiv31.symm x).1, abs_le.1 hx3]) (by linarith)

lemma isLocalRegularZeroSet_M1 : IsLocalRegularZeroSet M1 := by
  intro p hp
  change infDist (equiv31.symm p).1 Sigma2 ^ 2 + p 3 ^ 2 = 1 at hp
  set y := (equiv31.symm p).1
  have hdy : infDist y Sigma2 ≤ 1 :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg (p 3)]) zero_le_one
  have hdy3 : infDist y Sigma2 < 3 := by linarith
  have hc4 : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : Euclidean 4 => x i) :=
    fun i => (EuclideanSpace.proj i : Euclidean 4 →L[ℝ] ℝ).contDiff
  let pr : Fin 4 → Euclidean 4 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  -- Helper for the 3 rim cases!
  have hrim : ∀ c R sign : ℝ,
      ((c = 0 ∧ R = Rout ∧ sign = 1) ∨
        (c = Chole ∧ R = Rin ∧ sign = -1) ∨ (c = -Chole ∧ R = Rin ∧ sign = -1)) →
      0 ≤ sign * (√((y 0 - c) ^ 2 + y 1 ^ 2) - R) →
      ∃ (U : Set (Euclidean 4)) (g : Euclidean 4 → ℝ),
        IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
          (∀ x ∈ U, x ∈ M1 ↔ g x = 0) ∧ fderiv ℝ g p ≠ 0 := by
    intro c R sign hcase hzone
    have hsign2 : sign ^ 2 = 1 := by
      rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
    obtain ⟨s0, hs0, t0, ht0, hprof0⟩ :=
      exists_profOut_of_infDist_Sigma2_lt hcase (by norm_num : (0 : ℝ) < 2) (by norm_num)
        hzone (by linarith)
    obtain ⟨e0, hme0, hsub0, heq0, hsym0⟩ :=
      exists_open_smooth_inv_profOut s0 t0 (by linarith)
    let e := e0.restrOpen (Ioo (-(L0 + 10)) (L0 + 10) ×ˢ Ioo (-3 : ℝ) 3)
      (isOpen_Ioo.prod isOpen_Ioo)
    have hme : (s0, t0) ∈ e.source :=
      ⟨hme0, ⟨by linarith [hs0.1], by linarith [hs0.2]⟩, abs_lt.1 (by linarith : |t0| < 3)⟩
    let φ : Euclidean 4 → ℝ × ℝ :=
      fun x => (sign * (√((x 0 - c) ^ 2 + x 1 ^ 2) - R), x 2)
    have hφp : φ p = profOut (s0, t0) := hprof0
    have hφp_t : φ p ∈ e.target := by
      rw [hφp, ← heq0 (s0, t0) hme0]; exact e.map_source hme
    have hρp_pos : 0 < (p 0 - c) ^ 2 + p 1 ^ 2 := by
      have hR : 34 ≤ Rin := Rin_ge
      have hfst := congrArg Prod.fst hprof0
      simp only [profOut] at hfst
      have hρpos : 0 < √((y 0 - c) ^ 2 + y 1 ^ 2) := by
        rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · have hRo : Rout = 6 * Rin := rfl; linarith
        · have := alphaP_le_L0 hs0; have := cos_le_one (psi s0); have := cos_psi_nonneg s0
          have hRi : Rin = L0 + 10 := rfl; nlinarith [abs_lt.1 ht0]
        · have := alphaP_le_L0 hs0; have := cos_le_one (psi s0); have := cos_psi_nonneg s0
          have hRi : Rin = L0 + 10 := rfl; nlinarith [abs_lt.1 ht0]
      exact sq_pos_of_pos hρpos |>.trans_eq (sq_sqrt (by positivity))
    have hφ_smooth : ∀ x : Euclidean 4, 0 < (x 0 - c) ^ 2 + x 1 ^ 2 → ContDiffAt ℝ ∞ φ x := by
      intro x hx
      have hrt : ContDiffAt ℝ ∞ (fun z : Euclidean 4 => √((z 0 - c) ^ 2 + z 1 ^ 2)) x :=
        (contDiffAt_sqrt hx.ne').comp x
          ((((hc4 0).sub contDiff_const).pow 2 |>.add ((hc4 1).pow 2)).contDiffAt)
      exact (contDiffAt_const.mul (hrt.sub contDiffAt_const)).prodMk (hc4 2).contDiffAt
    let U : Set (Euclidean 4) := {x | 0 < (x 0 - c) ^ 2 + x 1 ^ 2} ∩ φ ⁻¹' e.target
    have hUo : IsOpen U := by
      have h1 : IsOpen {x : Euclidean 4 | 0 < (x 0 - c) ^ 2 + x 1 ^ 2} :=
        isOpen_lt continuous_const
          ((((PiLp.continuous_apply 2 _ 0).sub continuous_const).pow 2).add
            ((PiLp.continuous_apply 2 _ 1).pow 2))
      have hφc : Continuous φ :=
        (continuous_const.mul
          ((Real.continuous_sqrt.comp
            ((((PiLp.continuous_apply 2 _ 0).sub continuous_const).pow 2).add
              ((PiLp.continuous_apply 2 _ 1).pow 2))).sub continuous_const)).prodMk
          (PiLp.continuous_apply 2 _ 2)
      exact h1.inter (e.open_target.preimage hφc)
    have hpU : p ∈ U := ⟨hρp_pos, hφp_t⟩
    let g : Euclidean 4 → ℝ := fun x => (e.symm (φ x)).2 ^ 2 + x 3 ^ 2 - 1
    have hgs : ContDiffOn ℝ ∞ g U := by
      intro x hx
      refine ContDiffAt.contDiffWithinAt ?_
      have he_at : ContDiffAt ℝ ∞ e.symm (φ x) := hsym0.contDiffAt (e0.open_target.mem_nhds
        (by have := e.right_inv hx.2; rw [← this]; exact e0.map_source (e.map_target hx.2).1))
      exact ((((contDiff_snd.contDiffAt.comp (φ x) he_at).comp x (hφ_smooth x hx.1)).pow 2).add
        ((hc4 3).pow 2).contDiffAt).sub contDiffAt_const
    have hiff : ∀ x ∈ U, x ∈ M1 ↔ g x = 0 := by
      intro x hx
      set st := e.symm (φ x)
      have hst_src : st ∈ e.source := e.map_target hx.2
      have hprof_x : φ x = profOut st := by
        rw [← heq0 st hst_src.1]; exact (e.right_inv hx.2).symm
      have hinf := infDist_Sigma2_of_profOut hcase (y := (equiv31.symm x).1)
        (abs_lt.2 hst_src.2.1) (abs_lt.2 hst_src.2.2) hprof_x
      change infDist (equiv31.symm x).1 Sigma2 ^ 2 + x 3 ^ 2 = 1 ↔ st.2 ^ 2 + x 3 ^ 2 - 1 = 0
      rw [hinf, sq_abs, sub_eq_zero]
    refine ⟨U, g, hUo, hpU, hgs, hiff, ?_⟩
    -- Nonvanishing derivative at `p`: compose `g` with smooth curve `τ ↦ γ(τ)` in `U`!
    have hsym_p : e.symm (φ p) = (s0, t0) := by
      have : e (s0, t0) = φ p := by rw [hφp]; exact heq0 (s0, t0) hme0
      rw [← this, e.left_inv hme]
    have ht0_sq : t0 ^ 2 + p 3 ^ 2 = 1 := by
      have := (hiff p hpU).1 hp; simp only [g, hsym_p] at this; linarith
    intro hfd0
    have hgd : DifferentiableAt ℝ g p :=
      (hgs.contDiffAt (hUo.mem_nhds hpU)).differentiableAt (by simp)
    -- 1) Along `e₃`, derivative is `2 * p 3`, so `p 3 = 0`
    have hp3_zero : p 3 = 0 := by
      let γ3 : ℝ → Euclidean 4 := fun τ => p + τ • EuclideanSpace.single 3 (1 : ℝ)
      have hγ3 : HasDerivAt γ3 (EuclideanSpace.single 3 (1 : ℝ)) 0 := by
        simpa [γ3] using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single 3 (1 : ℝ))).const_add p
      have hγ30 : γ3 0 = p := by simp [γ3]
      have hcomp : HasDerivAt (g ∘ γ3) (fderiv ℝ g p (EuclideanSpace.single 3 1)) 0 :=
        HasFDerivAt.comp_hasDerivAt 0 (by rw [hγ30]; exact hgd.hasFDerivAt) hγ3
      have hdir : HasDerivAt (g ∘ γ3) (2 * p 3) 0 := by
        have heq : g ∘ γ3 = fun τ => t0 ^ 2 + (p 3 + τ) ^ 2 - 1 := by
          ext τ
          have hφ3 : φ (γ3 τ) = φ p := by simp [φ, γ3]
          simp [Function.comp_apply, g, hφ3, hsym_p, γ3]
        rw [heq]
        refine (((((hasDerivAt_id (0 : ℝ)).const_add (p 3)).pow 2).const_add (t0 ^ 2)).sub_const 1).congr_deriv
          (by norm_num)
      have := hcomp.unique hdir; rw [hfd0] at this; simp at this; linarith
    -- 2) Along normal curve `γn(τ)`, `φ (γn τ) = profOut (s0, t0 + τ)`, so `(g ∘ γn)(τ) = (t0 + τ)^2 - 1`,
    --    whose derivative at `0` is `2 * t0 = 0`, contradicting `t0^2 + 0^2 = 1`!
    set ρp := √((p 0 - c) ^ 2 + p 1 ^ 2)
    have hρp : 0 < ρp := sqrt_pos.2 hρp_pos
    let u0 := (p 0 - c) / ρp
    let u1 := p 1 / ρp
    have hu : u0 ^ 2 + u1 ^ 2 = 1 := by
      simp only [u0, u1]; field_simp [hρp.ne']; exact (sq_sqrt hρp_pos.le).symm
    let v : Euclidean 4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      ![sign * cos (psi s0) * u0, sign * cos (psi s0) * u1, sin (psi s0), 0]
    let γn : ℝ → Euclidean 4 := fun τ => p + τ • v
    have hγn : HasDerivAt γn v 0 := by
      simpa [γn] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have hγn0 : γn 0 = p := by simp [γn]
    have hcomp : HasDerivAt (g ∘ γn) (fderiv ℝ g p v) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (by rw [hγn0]; exact hgd.hasFDerivAt) hγn
    have hev : (g ∘ γn) =ᶠ[𝓝 (0 : ℝ)] fun τ => (t0 + τ) ^ 2 + p 3 ^ 2 - 1 := by
      have hst_cont : ContinuousAt (fun τ : ℝ => (s0, t0 + τ)) 0 :=
        continuousAt_const.prodMk (continuousAt_const.add continuousAt_id)
      have hmem1 : ∀ᶠ τ : ℝ in 𝓝 0, (s0, t0 + τ) ∈ e.source :=
        hst_cont.preimage_mem_nhds (e.open_source.mem_nhds (by simpa using hme))
      have hmem2 : ∀ᶠ τ : ℝ in 𝓝 0, 0 < ρp + τ * (sign * cos (psi s0)) :=
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).preimage_mem_nhds
          (Ioi_mem_nhds (show (0 : ℝ) < ρp + 0 * (sign * cos (psi s0)) by simpa using hρp))
      filter_upwards [hmem1, hmem2] with τ hτ1 hτ2
      have hφτ : φ (γn τ) = profOut (s0, t0 + τ) := by
        have hp0 : p 0 - c = ρp * u0 := (mul_div_cancel₀ _ hρp.ne').symm
        have hp1 : p 1 = ρp * u1 := (mul_div_cancel₀ _ hρp.ne').symm
        have hsq : ((γn τ) 0 - c) ^ 2 + (γn τ) 1 ^ 2 = (ρp + τ * (sign * cos (psi s0))) ^ 2 := by
          simp only [γn, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          calc (p 0 + τ * (sign * cos (psi s0) * u0) - c) ^ 2 +
                (p 1 + τ * (sign * cos (psi s0) * u1)) ^ 2
              = ((p 0 - c) + τ * (sign * cos (psi s0)) * u0) ^ 2 +
                (p 1 + τ * (sign * cos (psi s0)) * u1) ^ 2 := by ring
            _ = (ρp + τ * (sign * cos (psi s0))) ^ 2 * (u0 ^ 2 + u1 ^ 2) := by
                rw [hp0, hp1]; ring
            _ = _ := by rw [hu, mul_one]
        have hf0 : sign * (ρp - R) = alphaP s0 + t0 * cos (psi s0) := congrArg Prod.fst hprof0
        have hs0' : p 2 = betaP s0 + t0 * sin (psi s0) := congrArg Prod.snd hprof0
        ext
        · simp only [φ, hsq, sqrt_sq hτ2.le, profOut]
          calc sign * (ρp + τ * (sign * cos (psi s0)) - R)
              = sign * (ρp - R) + sign ^ 2 * τ * cos (psi s0) := by ring
            _ = alphaP s0 + (t0 + τ) * cos (psi s0) := by rw [hf0, hsign2]; ring
        · simp only [φ, γn, v, profOut, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            WithLp.equiv_symm_apply, Matrix.cons_val]
          change p 2 + τ * sin (psi s0) = betaP s0 + (t0 + τ) * sin (psi s0)
          linarith
      have he_eq : e.symm (φ (γn τ)) = (s0, t0 + τ) := by
        have hfe : e (s0, t0 + τ) = profOut (s0, t0 + τ) := heq0 _ hτ1.1
        rw [hφτ, ← hfe, e.left_inv hτ1]
      change (e.symm (φ (γn τ))).2 ^ 2 + (γn τ) 3 ^ 2 - 1 = (t0 + τ) ^ 2 + p 3 ^ 2 - 1
      have h3z : (γn τ) 3 = p 3 := by simp [γn, v]
      rw [he_eq, h3z]
    have hdir : HasDerivAt (g ∘ γn) (2 * t0) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).const_add t0).pow 2 |>.add_const (p 3 ^ 2)
        |>.sub_const 1).congr_deriv (by norm_num)).congr_of_eventuallyEq hev
    have ht0_zero : t0 = 0 := by
      have := hcomp.unique hdir; rw [hfd0] at this; simp at this; linarith
    rw [ht0_zero, hp3_zero] at ht0_sq; norm_num at ht0_sq
  -- Dispatch on `(p 0, p 1)`: either in one of the 3 rim zones or in `plateDo`!
  by_cases h1 : Rout ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2
  · refine hrim 0 Rout 1 (Or.inl ⟨rfl, rfl, rfl⟩) ?_
    have : Rout ≤ √(p 0 ^ 2 + p 1 ^ 2) := le_sqrt_of_sq_le h1
    simpa [y] using sub_nonneg.2 this
  · by_cases h2 : (p 0 - Chole) ^ 2 + p 1 ^ 2 ≤ Rin ^ 2
    · refine hrim Chole Rin (-1) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_
      have : √((p 0 - Chole) ^ 2 + p 1 ^ 2) ≤ Rin := by
        rw [← sqrt_sq (by linarith [Rin_ge] : 0 ≤ Rin)]; exact sqrt_le_sqrt h2
      change 0 ≤ -1 * (√((p 0 - Chole) ^ 2 + p 1 ^ 2) - Rin); linarith
    · by_cases h3 : (p 0 + Chole) ^ 2 + p 1 ^ 2 ≤ Rin ^ 2
      · refine hrim (-Chole) Rin (-1) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) ?_
        have : √((p 0 - -Chole) ^ 2 + p 1 ^ 2) ≤ Rin := by
          rw [← sqrt_sq (by linarith [Rin_ge] : 0 ≤ Rin)]
          exact sqrt_le_sqrt (by simpa [sub_neg_eq_add] using h3)
        change 0 ≤ -1 * (√((p 0 - -Chole) ^ 2 + p 1 ^ 2) - Rin); linarith
      · -- `(p 0, p 1) ∈ plateDo`!
        have hpD : (p 0, p 1) ∈ plateDo := ⟨not_le.1 h1, not_le.1 h2, not_le.1 h3⟩
        have hD_sub : plateDo ⊆ plateD := fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
        have hmin := infDist_Sigma2_on_plateD (hD_sub hpD) hdy3
        have hH : 8 ≤ H0 := H0_gt
        have hflat : ∀ sgn : ℝ, sgn ^ 2 = 1 → |p 2 - sgn * H0| < 3 →
            ∃ (U : Set (Euclidean 4)) (g : Euclidean 4 → ℝ),
              IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
                (∀ x ∈ U, x ∈ M1 ↔ g x = 0) ∧ fderiv ℝ g p ≠ 0 := by
          intro sgn hsgn hpz
          let U : Set (Euclidean 4) :=
            {x | (x 0, x 1) ∈ plateDo ∧ |x 2 - sgn * H0| < 3}
          have hUo : IsOpen U :=
            (isOpen_plateDo.preimage (f := fun x : Euclidean 4 => (x 0, x 1))
              ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1))).inter
              (isOpen_lt (f := fun x : Euclidean 4 => |x 2 - sgn * H0|)
                (continuous_abs.comp ((PiLp.continuous_apply 2 _ 2).sub continuous_const))
                continuous_const)
          let g : Euclidean 4 → ℝ := fun x => (x 2 - sgn * H0) ^ 2 + x 3 ^ 2 - 1
          have hgs : ContDiff ℝ ∞ g :=
            ((((hc4 2).sub contDiff_const).pow 2).add ((hc4 3).pow 2)).sub contDiff_const
          have hiff : ∀ x ∈ U, x ∈ M1 ↔ g x = 0 := by
            intro x ⟨hxD, hxz⟩
            have hle3 : infDist (equiv31.symm x).1 Sigma2 < 3 := by
              let q : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x 0, x 1, sgn * H0]
              have hqS : q ∈ Sigma2 := by
                have : sgn = 1 ∨ sgn = -1 := sq_eq_one_iff.1 hsgn
                rcases this with rfl | rfl
                · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hD_sub hxD, by simp [q]⟩)))
                · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hD_sub hxD, by simp [q]⟩)))
              refine lt_of_le_of_lt (infDist_le_dist_of_mem hqS) ?_
              rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
              simpa [q, Real.dist_eq, sqrt_sq_eq_abs] using hxz
            have hm := infDist_Sigma2_on_plateD (hD_sub hxD) hle3
            have hmeq : min |x 2 - H0| |x 2 + H0| = |x 2 - sgn * H0| := by
              rcases sq_eq_one_iff.1 hsgn with rfl | rfl
              · simp only [one_mul] at hxz ⊢
                exact min_eq_left (by
                  rw [abs_of_pos (by linarith [(abs_lt.1 hxz).1] : 0 < x 2 + H0)]
                  linarith [abs_lt.1 hxz])
              · simp only [neg_one_mul, sub_neg_eq_add] at hxz ⊢
                exact min_eq_right (by
                  rw [abs_of_neg (by linarith [(abs_lt.1 hxz).2] : x 2 - H0 < 0)]
                  linarith [abs_lt.1 hxz])
            change infDist (equiv31.symm x).1 Sigma2 ^ 2 + x 3 ^ 2 = 1 ↔
              (x 2 - sgn * H0) ^ 2 + x 3 ^ 2 - 1 = 0
            have hx2 : (equiv31.symm x).1 2 = x 2 := rfl
            rw [hm, hx2, hmeq, sq_abs, sub_eq_zero]
          refine ⟨U, g, hUo, ⟨hpD, hpz⟩, hgs.contDiffOn, hiff, ?_⟩
          have hfd : HasFDerivAt g
              ((2 * (p 2 - sgn * H0)) • pr 2 + (2 * p 3) • pr 3) p := by
            have h2' : HasFDerivAt (fun x : Euclidean 4 => (x 2 - sgn * H0) ^ 2)
                ((2 * (p 2 - sgn * H0)) • pr 2) p :=
              ((((pr 2).hasFDerivAt).sub_const (sgn * H0)).pow 2).congr_fderiv
                (by ext v; simp [pr])
            have h3' : HasFDerivAt (fun x : Euclidean 4 => x 3 ^ 2) ((2 * p 3) • pr 3) p :=
              (((pr 3).hasFDerivAt).pow 2).congr_fderiv (by ext v; simp [pr])
            exact (h2'.add h3').sub_const 1
          intro h0
          rw [hfd.fderiv] at h0
          have e2 := congrArg (fun L => L (EuclideanSpace.single 2 1)) h0
          have e3 := congrArg (fun L => L (EuclideanSpace.single 3 1)) h0
          simp [pr] at e2 e3
          have hg0 := (hiff p ⟨hpD, hpz⟩).1 hp
          simp only [g] at hg0; nlinarith
        have hlt_min : min |p 2 - H0| |p 2 + H0| < 3 := by
          change min |y 2 - H0| |y 2 + H0| < 3; linarith
        rcases min_lt_iff.1 hlt_min with ha | hb
        · exact hflat 1 (by norm_num) (by simpa using ha)
        · exact hflat (-1) (by norm_num) (by simpa [sub_neg_eq_add] using hb)

lemma isConnected_M1 : IsConnected M1 := by
  -- Every `x ∈ M1` connects along the vertical circle `(y, cos θ)` to `Sigma2 × {1}`:
  -- specifically `M1 = {x | d(y, Σ₂)² + x₃² = 1}`: by our signed-distance parametrization,
  -- every `x ∈ M1` lies on an arc `θ ↦ (p_Σ + (cos θ) • ν, sin θ)` connecting `x` to `(p_Σ, 1) ∈ Σ₂ × {1}`!
  let topRing : Set (Euclidean 4) := {x | (equiv31.symm x).1 ∈ Sigma2 ∧ x 3 = 1}
  have htop_eq : topRing = (fun q : Euclidean 3 => equiv31 (q, 1)) '' Sigma2 := by
    ext x; constructor
    · rintro ⟨hq, hx3⟩; refine ⟨(equiv31.symm x).1, hq, ?_⟩
      apply equiv31.symm.injective; ext <;> simp [hx3]
    · rintro ⟨q, hq, rfl⟩; simp [topRing, hq]
  have htop_conn : IsConnected topRing := by
    rw [htop_eq]
    exact isConnected_Sigma2.image _
      (equiv31.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have htop_sub : topRing ⊆ M1 := by
    rintro x ⟨hq, hx3⟩
    change infDist (equiv31.symm x).1 Sigma2 ^ 2 + x 3 ^ 2 = 1
    rw [infDist_zero_of_mem hq, hx3]; norm_num
  refine ⟨htop_conn.nonempty.mono htop_sub, ?_⟩
  -- For every `x ∈ M1`, build a unit vector `ν : Euclidean 3` and `q ∈ Sigma2` and `t0` with
  -- `t0^2 + x 3 ^ 2 = 1`, `(equiv31.symm x).1 = q + t0 • ν`, and `∀ t, |t| ≤ 1 → infDist (q + t • ν) Sigma2 = |t|`!
  have harc : ∀ x ∈ M1, ∃ q ∈ Sigma2, ∃ ν : Euclidean 3, ∃ t0 : ℝ,
      t0 ^ 2 + x 3 ^ 2 = 1 ∧ (equiv31.symm x).1 = q + t0 • ν ∧
      ∀ t : ℝ, |t| ≤ 1 → infDist (q + t • ν) Sigma2 = |t| := by
    intro x hx
    change infDist (equiv31.symm x).1 Sigma2 ^ 2 + x 3 ^ 2 = 1 at hx
    set y := (equiv31.symm x).1
    have hdy3 : infDist y Sigma2 < 3 := by
      have : infDist y Sigma2 ≤ 1 := le_of_sq_le_sq (by nlinarith [sq_nonneg (x 3)]) zero_le_one
      linarith
    have hrim_arc : ∀ c R sign : ℝ,
        ((c = 0 ∧ R = Rout ∧ sign = 1) ∨
          (c = Chole ∧ R = Rin ∧ sign = -1) ∨ (c = -Chole ∧ R = Rin ∧ sign = -1)) →
        0 ≤ sign * (√((y 0 - c) ^ 2 + y 1 ^ 2) - R) →
        ∃ q ∈ Sigma2, ∃ ν : Euclidean 3, ∃ t0 : ℝ,
          t0 ^ 2 + x 3 ^ 2 = 1 ∧ y = q + t0 • ν ∧
          ∀ t : ℝ, |t| ≤ 1 → infDist (q + t • ν) Sigma2 = |t| := by
      intro c R sign hcase hzone
      have hsign2 : sign ^ 2 = 1 := by
        rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
      have hdy2 : infDist y Sigma2 < 2 := by
        have : infDist y Sigma2 ≤ 1 := le_of_sq_le_sq (by nlinarith [sq_nonneg (x 3)]) zero_le_one
        linarith
      obtain ⟨s0, hs0, t0, ht0, hprof0⟩ :=
        exists_profOut_of_infDist_Sigma2_lt hcase (by norm_num : (0 : ℝ) < 2) (by norm_num)
          hzone hdy2
      have hinf0 := infDist_Sigma2_of_profOut hcase
        (show |s0| < L0 + 10 by rw [abs_lt]; exact ⟨by linarith [hs0.1], by linarith [hs0.2]⟩)
        (by linarith : |t0| < 3) hprof0
      have ht0_sq : t0 ^ 2 + x 3 ^ 2 = 1 := by rwa [hinf0, sq_abs] at hx
      set ρ := √((y 0 - c) ^ 2 + y 1 ^ 2)
      have hρ_pos : 0 < ρ := by
        have hR : 34 ≤ Rin := Rin_ge
        have hfst := congrArg Prod.fst hprof0; simp only [profOut] at hfst
        rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · have hRo : Rout = 6 * Rin := rfl; linarith
        · have := alphaP_le_L0 hs0; have := cos_le_one (psi s0); have := cos_psi_nonneg s0
          have hRi : Rin = L0 + 10 := rfl; nlinarith [abs_lt.1 ht0]
        · have := alphaP_le_L0 hs0; have := cos_le_one (psi s0); have := cos_psi_nonneg s0
          have hRi : Rin = L0 + 10 := rfl; nlinarith [abs_lt.1 ht0]
      let u0 := (y 0 - c) / ρ
      let u1 := y 1 / ρ
      have hu : u0 ^ 2 + u1 ^ 2 = 1 := by
        simp only [u0, u1]; field_simp [hρ_pos.ne']; exact (sq_sqrt (by positivity)).symm
      let r0 := R + sign * alphaP s0
      have hr0_ge : 10 ≤ r0 := by
        have hR : 34 ≤ Rin := Rin_ge
        rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · have : 0 ≤ alphaP s0 := by
            rcases eq_or_lt_of_le hs0.1 with rfl | h1
            · simp [alphaP_of_le le_rfl]
            · rcases eq_or_lt_of_le hs0.2 with rfl | h2
              · simp [alphaP_of_ge le_rfl]
              · exact (alphaP_pos ⟨h1, h2⟩).le
          simp only [r0, Rout]; linarith
        · have := alphaP_le_L0 hs0; simp only [r0, Rin]; linarith
        · have := alphaP_le_L0 hs0; simp only [r0, Rin]; linarith
      let q : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![c + r0 * u0, r0 * u1, betaP s0]
      let ν : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![sign * cos (psi s0) * u0, sign * cos (psi s0) * u1, sin (psi s0)]
      have hqt_ρ : ∀ t : ℝ, |t| ≤ 1 →
          √(((q + t • ν) 0 - c) ^ 2 + (q + t • ν) 1 ^ 2) = r0 + t * sign * cos (psi s0) := by
        intro t ht
        have hnn : 0 ≤ r0 + t * sign * cos (psi s0) := by
          have : |t * sign * cos (psi s0)| ≤ 1 := by
            rw [abs_mul, abs_mul, show |sign| = 1 by
              rcases sq_eq_one_iff.1 hsign2 with rfl | rfl <;> norm_num, mul_one]
            exact mul_le_one₀ ht (abs_nonneg _) (abs_cos_le_one _)
          linarith [(abs_le.1 this).1]
        have hsq : ((q + t • ν) 0 - c) ^ 2 + (q + t • ν) 1 ^ 2 =
            (r0 + t * sign * cos (psi s0)) ^ 2 := by
          simp only [q, ν, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          calc (c + r0 * u0 + t * (sign * cos (psi s0) * u0) - c) ^ 2 +
                (r0 * u1 + t * (sign * cos (psi s0) * u1)) ^ 2
              = (r0 + t * sign * cos (psi s0)) ^ 2 * (u0 ^ 2 + u1 ^ 2) := by ring
            _ = _ := by rw [hu, mul_one]
        rw [hsq, sqrt_sq hnn]
      have hqS : q ∈ Sigma2 := by
        have h0 := hqt_ρ 0 (by norm_num)
        simp only [zero_smul, add_zero, zero_mul] at h0
        rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact Or.inl (Or.inl (Or.inr ⟨s0, hs0, by simpa [r0] using h0, rfl⟩))
        · exact Or.inl (Or.inr ⟨s0, hs0, by simpa [r0, sub_eq_add_neg] using h0, rfl⟩)
        · exact Or.inr ⟨s0, hs0, by simpa [r0, sub_eq_add_neg] using h0, rfl⟩
      have hy_eq : y = q + t0 • ν := by
        have hf0 := congrArg Prod.fst hprof0; have hs0' := congrArg Prod.snd hprof0
        simp only [profOut] at hf0 hs0'
        have hρ_val : ρ = r0 + t0 * sign * cos (psi s0) := by
          calc ρ = R + sign ^ 2 * (ρ - R) := by rw [hsign2]; ring
            _ = R + sign * (sign * (ρ - R)) := by ring
            _ = R + sign * (alphaP s0 + t0 * cos (psi s0)) := by rw [hf0]
            _ = r0 + t0 * sign * cos (psi s0) := by simp only [r0]; ring
        have hy0 : y 0 = c + ρ * u0 := by simp only [u0]; rw [mul_div_cancel₀ _ hρ_pos.ne']; ring
        have hy1 : y 1 = ρ * u1 := (mul_div_cancel₀ _ hρ_pos.ne').symm
        ext i; fin_cases i
        · simp [q, ν]; rw [hy0, hρ_val]; ring
        · simp [q, ν]; rw [hy1, hρ_val]; ring
        · simp [q, ν]; linarith
      refine ⟨q, hqS, ν, t0, ht0_sq, hy_eq, fun t ht => ?_⟩
      refine infDist_Sigma2_of_profOut hcase
        (show |s0| < L0 + 10 by rw [abs_lt]; exact ⟨by linarith [hs0.1], by linarith [hs0.2]⟩)
        (by linarith : |t| < 3) ?_
      rw [hqt_ρ t ht]
      ext
      · simp only [profOut, r0]
        calc sign * (R + sign * alphaP s0 + t * sign * cos (psi s0) - R)
            = sign ^ 2 * (alphaP s0 + t * cos (psi s0)) := by ring
          _ = alphaP s0 + t * cos (psi s0) := by rw [hsign2, one_mul]
      · simp [q, ν, profOut]
    by_cases h1 : Rout ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2
    · exact hrim_arc 0 Rout 1 (Or.inl ⟨rfl, rfl, rfl⟩)
        (by simpa using sub_nonneg.2 (le_sqrt_of_sq_le h1))
    · by_cases h2 : (y 0 - Chole) ^ 2 + y 1 ^ 2 ≤ Rin ^ 2
      · refine hrim_arc Chole Rin (-1) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_
        have : √((y 0 - Chole) ^ 2 + y 1 ^ 2) ≤ Rin := by
          rw [← sqrt_sq (by linarith [Rin_ge] : 0 ≤ Rin)]; exact sqrt_le_sqrt h2
        linarith
      · by_cases h3 : (y 0 + Chole) ^ 2 + y 1 ^ 2 ≤ Rin ^ 2
        · refine hrim_arc (-Chole) Rin (-1) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) ?_
          have : √((y 0 - -Chole) ^ 2 + y 1 ^ 2) ≤ Rin := by
            rw [← sqrt_sq (by linarith [Rin_ge] : 0 ≤ Rin)]
            exact sqrt_le_sqrt (by simpa [sub_neg_eq_add] using h3)
          linarith
        · have hyD : (y 0, y 1) ∈ plateD := ⟨(not_le.1 h1).le, (not_le.1 h2).le, (not_le.1 h3).le⟩
          have hm := infDist_Sigma2_on_plateD hyD hdy3
          have hH : 8 ≤ H0 := H0_gt
          rcases le_total |y 2 - H0| |y 2 + H0| with hle | hle
          · rw [min_eq_left hle] at hm
            let q : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![y 0, y 1, H0]
            refine ⟨q, Or.inl (Or.inl (Or.inl (Or.inl ⟨hyD, rfl⟩))),
              EuclideanSpace.single 2 1, y 2 - H0, by rwa [hm, sq_abs] at hx,
              by ext i; fin_cases i <;> simp [q], fun t ht => ?_⟩
            have hqd : infDist (q + t • EuclideanSpace.single 2 (1 : ℝ)) Sigma2 < 3 := by
              refine lt_of_le_of_lt (infDist_le_dist_of_mem
                (show q ∈ Sigma2 from Or.inl (Or.inl (Or.inl (Or.inl ⟨hyD, rfl⟩))))) ?_
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                PiLp.norm_single, norm_one, mul_one]; linarith
            rw [infDist_Sigma2_on_plateD (by simpa [q] using hyD) hqd]
            have h0 : ((q + t • EuclideanSpace.single 2 (1 : ℝ) : Euclidean 3)) 2 = H0 + t := by simp [q]
            rw [h0, add_sub_cancel_left, min_eq_left (by
              rw [abs_of_pos (by linarith [(abs_le.1 ht).1] : 0 < H0 + t + H0)]
              linarith [abs_le.1 ht])]
          · rw [min_eq_right hle] at hm
            let q : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![y 0, y 1, -H0]
            refine ⟨q, Or.inl (Or.inl (Or.inl (Or.inr ⟨hyD, rfl⟩))),
              EuclideanSpace.single 2 1, y 2 + H0, by rwa [hm, sq_abs] at hx,
              by ext i; fin_cases i <;> simp [q], fun t ht => ?_⟩
            have hqd : infDist (q + t • EuclideanSpace.single 2 (1 : ℝ)) Sigma2 < 3 := by
              refine lt_of_le_of_lt (infDist_le_dist_of_mem
                (show q ∈ Sigma2 from Or.inl (Or.inl (Or.inl (Or.inr ⟨hyD, rfl⟩))))) ?_
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                PiLp.norm_single, norm_one, mul_one]; linarith
            rw [infDist_Sigma2_on_plateD (by simpa [q] using hyD) hqd]
            have h0 : ((q + t • EuclideanSpace.single 2 (1 : ℝ) : Euclidean 3)) 2 = -H0 + t := by simp [q]
            rw [h0, show -H0 + t + H0 = t by ring, min_eq_right (by
              rw [abs_of_neg (by linarith [(abs_le.1 ht).2] : -H0 + t - H0 < 0)]
              linarith [abs_le.1 ht])]
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have hjoin : ∀ x ∈ M1, ∃ S : Set (Euclidean 4), S ⊆ M1 ∧ IsPreconnected S ∧
      x ∈ S ∧ (topRing ∩ S).Nonempty := by
    intro x hx
    obtain ⟨q, hqS, ν, t0, ht0, hy, hdist⟩ := harc x hx
    set θ0 := Complex.arg ⟨t0, x 3⟩
    have hn : ‖(⟨t0, x 3⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [← sq, ht0]
    let γ : ℝ → Euclidean 4 := fun θ => equiv31 (q + cos θ • ν, sin θ)
    have hγc : Continuous γ :=
      equiv31.continuous.comp
        ((continuous_const.add (continuous_cos.smul continuous_const)).prodMk continuous_sin)
    have hγM : ∀ θ, γ θ ∈ M1 := fun θ => by
      simp only [M1, mem_ofPred_eq, γ, ContinuousLinearEquiv.symm_apply_apply]
      have h3 : (equiv31 (q + cos θ • ν, sin θ)) 3 = sin θ := equiv31_apply_last _
      rw [h3]
      rw [hdist (cos θ) (abs_cos_le_one θ), sq_abs, cos_sq_add_sin_sq]
    have hγ0 : γ θ0 = x := by
      apply equiv31.symm.injective
      have hc : cos θ0 = t0 := by simpa [hn] using Complex.norm_mul_cos_arg ⟨t0, x 3⟩
      have hsi : sin θ0 = x 3 := by simpa [hn] using Complex.norm_mul_sin_arg ⟨t0, x 3⟩
      ext <;> simp [γ, hc, hsi, ← hy]
    have hγtop : γ (π / 2) ∈ topRing := by simp [γ, topRing, hqS]
    refine ⟨γ '' Set.uIcc θ0 (π / 2), by rintro _ ⟨θ, _, rfl⟩; exact hγM θ,
      isPreconnected_uIcc.image γ hγc.continuousOn,
      ⟨θ0, Set.left_mem_uIcc, hγ0⟩, ⟨γ (π / 2), hγtop, ⟨π / 2, Set.right_mem_uIcc, rfl⟩⟩⟩
  obtain ⟨Sa, hSa, hpa, haS, qa, hqa1, hqa2⟩ := hjoin a ha
  obtain ⟨Sb, hSb, hpb, hbS, qb, hqb1, hqb2⟩ := hjoin b hb
  refine ⟨topRing ∪ Sa ∪ Sb, union_subset (union_subset htop_sub hSa) hSb,
    Or.inl (Or.inr haS), Or.inr hbS, ?_⟩
  exact (htop_conn.isPreconnected.union' ⟨qa, hqa1, hqa2⟩ hpa).union'
    ⟨qb, Or.inl hqb1, hqb2⟩ hpb

/-- Exact distance from `x ∈ ℝ⁴` to `M₁`: for `infDist x M₁ < 3/2`,
`infDist x M₁ = |√(infDist (x₀, x₁, x₂) Σ₂ ^ 2 + x₃ ^ 2) - 1|`. -/
lemma infDist_M1_lt_iff {x : Euclidean 4} {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    infDist x M1 < r ↔
      (1 - r < √(infDist (equiv31.symm x).1 Sigma2 ^ 2 + x 3 ^ 2) ∧
       √(infDist (equiv31.symm x).1 Sigma2 ^ 2 + x 3 ^ 2) < 1 + r) := by
  set y := (equiv31.symm x).1
  set d := infDist y Sigma2
  set Q := √(d ^ 2 + x 3 ^ 2)
  have hge : |Q - 1| ≤ infDist x M1 := by
    refine (le_infDist isConnected_M1.nonempty).2 fun z hz => ?_
    change infDist (equiv31.symm z).1 Sigma2 ^ 2 + z 3 ^ 2 = 1 at hz
    set dz := infDist (equiv31.symm z).1 Sigma2
    have h1 : |d - dz| ≤ dist y (equiv31.symm z).1 :=
      abs_sub_le_iff.2
        ⟨by linarith [infDist_le_infDist_add_dist (x := y) (y := (equiv31.symm z).1) (s := Sigma2)],
         by linarith [infDist_le_infDist_add_dist (x := (equiv31.symm z).1) (y := y) (s := Sigma2),
           dist_comm y (equiv31.symm z).1]⟩
    have h1s : (d - dz) ^ 2 ≤ dist y (equiv31.symm z).1 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 : dist y (equiv31.symm z).1 ^ 2 + (x 3 - z 3) ^ 2 = dist x z ^ 2 := by
      rw [EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_four, Fin.sum_univ_three]
      simp only [Real.dist_eq, sq_abs]; rfl
    calc |Q - 1| = |√(d ^ 2 + x 3 ^ 2) - √(dz ^ 2 + z 3 ^ 2)| := by rw [hz, sqrt_one]
      _ ≤ √((d - dz) ^ 2 + (x 3 - z 3) ^ 2) := sqrt_sub_sqrt_le_sqrt2
      _ ≤ √(dist x z ^ 2) := sqrt_le_sqrt (by linarith)
      _ = dist x z := sqrt_sq dist_nonneg
  constructor
  · intro hlt
    have habs : |Q - 1| < r := lt_of_le_of_lt hge hlt
    exact ⟨by linarith [(abs_lt.1 habs).1], by linarith [(abs_lt.1 habs).2]⟩
  · rintro ⟨h1, h2⟩
    have habs : |Q - 1| < r := abs_lt.2 ⟨by linarith, by linarith⟩
    have hd_lt : d < 3 := by
      have : d ≤ Q := le_sqrt_of_sq_le (by linarith [sq_nonneg (x 3)])
      linarith [hr.2]
    -- Construct witness `z ∈ M1` with `dist x z = |Q - 1| < r`!
    rcases eq_or_ne d 0 with hd0 | hd0
    · have hyS : y ∈ Sigma2 :=
        (isCompact_Sigma2.isClosed.mem_iff_infDist_zero isConnected_Sigma2.nonempty).2 hd0
      let s3 : ℝ := if 0 ≤ x 3 then 1 else -1
      have hs3_sq : s3 ^ 2 = 1 := by simp only [s3]; split_ifs <;> norm_num
      have hs3_abs : |x 3 - s3| = |(|x 3| - 1)| := by
        simp only [s3]; split_ifs with h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg (not_le.1 h), show x 3 - -1 = -(-x 3 - 1) by ring, abs_neg]
      let z : Euclidean 4 := equiv31 (y, s3)
      have hzM : z ∈ M1 := by
        have h3z : z 3 = s3 := rfl
        simp only [M1, mem_ofPred_eq, h3z]
        simp only [z, ContinuousLinearEquiv.symm_apply_apply, hs3_sq]
        change d ^ 2 + 1 = 1; rw [hd0]; norm_num
      have hdz : dist x z = |Q - 1| := by
        have hQ : Q = |x 3| := by simp [Q, hd0, sqrt_sq_eq_abs]
        have h0 : z 0 = x 0 := rfl
        have h1' : z 1 = x 1 := rfl
        have h2' : z 2 = x 2 := rfl
        have h3' : z 3 = s3 := rfl
        rw [hQ, ← hs3_abs, EuclideanSpace.dist_eq, Fin.sum_univ_four, h0, h1', h2', h3']
        simp [Real.dist_eq, sqrt_sq_eq_abs]
      exact lt_of_le_of_lt (infDist_le_dist_of_mem hzM) (hdz ▸ habs)
    · have hdp : 0 < d := lt_of_le_of_ne infDist_nonneg hd0.symm
      have hQp : 0 < Q := lt_of_lt_of_le hdp (le_sqrt_of_sq_le (by linarith [sq_nonneg (x 3)]))
      -- Move `y` along its closest-point ray to distance `d / Q ≤ 1 < 3` from `Σ₂`!
      obtain ⟨q, hqS, hdeq⟩ := isCompact_Sigma2.exists_infDist_eq_dist isConnected_Sigma2.nonempty y
      set lam := d / Q
      have hlam0 : 0 ≤ lam := by positivity
      have hlam1 : lam ≤ 1 := (div_le_one hQp).2 (le_sqrt_of_sq_le (by linarith [sq_nonneg (x 3)]))
      -- Point `y' = q + (1 / Q) • (y - q)` has `dist y' q = d / Q` and `dist y y' + dist y' q = d`:
      -- wait: if `Q ≥ 1` (`1 / Q ≤ 1`), `y'` lies ON the segment `[q, y]`, so `infDist y' Σ₂ = d / Q` AUTOMATICALLY by triangle inequality!!
      -- If `Q < 1` (`1 / Q > 1`), use our 4-zone normal ray (length `d / Q ≤ 1 < 3`, so `infDist y' Σ₂ = d / Q`!!)!
      have hex_y' : ∃ y' : Euclidean 3, infDist y' Sigma2 = d / Q ∧
          dist y y' = |1 - 1 / Q| * d := by
        rcases le_or_gt 1 Q with hQ1 | hQ1
        · set c1 := 1 / Q
          have hc1_0 : 0 ≤ c1 := by positivity
          have hc1_1 : c1 ≤ 1 := div_le_one_of_le₀ hQ1 hQp.le
          let y' : Euclidean 3 := q + c1 • (y - q)
          have hdyy' : dist y y' = (1 - c1) * d := by
            have : y - y' = (1 - c1) • (y - q) := by simp only [y']; module
            rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
              ← dist_eq_norm, hdeq.symm]
          have hdy'q : dist y' q = c1 * d := by
            rw [show y' = q + c1 • (y - q) from rfl, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_nonneg hc1_0, ← dist_eq_norm, hdeq.symm]
          have hinf_y' : infDist y' Sigma2 = c1 * d := by
            apply le_antisymm (hdy'q ▸ infDist_le_dist_of_mem hqS)
            have := infDist_le_infDist_add_dist (x := y) (y := y') (s := Sigma2)
            change d ≤ infDist y' Sigma2 + dist y y' at this
            linarith
          exact ⟨y', by rw [hinf_y']; simp [c1, div_eq_mul_inv, mul_comm],
            by rw [hdyy', abs_of_nonneg (by linarith)]⟩
        · -- `0 < Q < 1`, so `d ≤ Q < 1`! Move outward along unit normal `ν` to distance `d / Q ≤ 1`!
          have hrim_ray : ∀ c R sign : ℝ,
              ((c = 0 ∧ R = Rout ∧ sign = 1) ∨
                (c = Chole ∧ R = Rin ∧ sign = -1) ∨ (c = -Chole ∧ R = Rin ∧ sign = -1)) →
              0 ≤ sign * (√((y 0 - c) ^ 2 + y 1 ^ 2) - R) →
              ∃ y' : Euclidean 3, infDist y' Sigma2 = d / Q ∧ dist y y' = |1 - 1 / Q| * d := by
            intro c R sign hcase hzone
            have hsign2 : sign ^ 2 = 1 := by
              rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
            obtain ⟨s0, hs0, t0, ht0, hprof0⟩ :=
              exists_profOut_of_infDist_Sigma2_lt hcase (by norm_num : (0 : ℝ) < 3) le_rfl
                hzone hd_lt
            have hd_t0 : d = |t0| := infDist_Sigma2_of_profOut hcase
              (show |s0| < L0 + 10 by rw [abs_lt]; exact ⟨by linarith [hs0.1], by linarith [hs0.2]⟩)
              (by linarith) hprof0
            set t1 := t0 / Q
            have ht1_abs : |t1| = d / Q := by rw [abs_div, ← hd_t0, abs_of_pos hQp]
            set ρ := √((y 0 - c) ^ 2 + y 1 ^ 2)
            have hρ_pos : 0 < ρ := by
              have hR : 34 ≤ Rin := Rin_ge
              have hf := congrArg Prod.fst hprof0; simp only [profOut] at hf
              rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
              · have hRo : Rout = 6 * Rin := rfl; linarith
              · have := alphaP_le_L0 hs0; have := cos_le_one (psi s0); have := cos_psi_nonneg s0
                have hRi : Rin = L0 + 10 := rfl; nlinarith [abs_lt.1 ht0]
              · have := alphaP_le_L0 hs0; have := cos_le_one (psi s0); have := cos_psi_nonneg s0
                have hRi : Rin = L0 + 10 := rfl; nlinarith [abs_lt.1 ht0]
            let u0 := (y 0 - c) / ρ; let u1 := y 1 / ρ
            have hu : u0 ^ 2 + u1 ^ 2 = 1 := by
              simp only [u0, u1]; field_simp [hρ_pos.ne']; exact (sq_sqrt (by positivity)).symm
            let ν : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
              ![sign * cos (psi s0) * u0, sign * cos (psi s0) * u1, sin (psi s0)]
            have hν : ‖ν‖ = 1 := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
              have : ‖ν 0‖ ^ 2 + ‖ν 1‖ ^ 2 + ‖ν 2‖ ^ 2 = 1 := by
                simp only [ν, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                calc (sign * cos (psi s0) * u0) ^ 2 + (sign * cos (psi s0) * u1) ^ 2 + sin (psi s0) ^ 2
                    = sign ^ 2 * cos (psi s0) ^ 2 * (u0 ^ 2 + u1 ^ 2) + sin (psi s0) ^ 2 := by ring
                  _ = 1 := by rw [hsign2, hu, one_mul, mul_one, cos_sq_add_sin_sq]
              rw [this, sqrt_one]
            let y' : Euclidean 3 := y + (t1 - t0) • ν
            have hρ' : 0 ≤ ρ + (t1 - t0) * sign * cos (psi s0) := by
              have hR : 34 ≤ Rin := Rin_ge
              have hf := congrArg Prod.fst hprof0; simp only [profOut] at hf
              have hdt : |(t1 - t0) * sign * cos (psi s0)| ≤ 3 := by
                have h1 : |t1 - t0| ≤ 3 := by
                  have ht1_1 : |t1| ≤ 1 := ht1_abs.symm ▸ hlam1
                  rw [abs_le]
                  rcases le_or_gt 0 t0 with ht0p | ht0n
                  · have ht1p : 0 ≤ t1 := div_nonneg ht0p hQp.le
                    exact ⟨by linarith [(abs_lt.1 ht0).2], by linarith [(abs_le.1 ht1_1).2]⟩
                  · have ht1n : t1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht0n.le hQp.le
                    exact ⟨by linarith [(abs_le.1 ht1_1).1], by linarith [(abs_lt.1 ht0).1]⟩
                rw [abs_mul, abs_mul, show |sign| = 1 by
                  rcases sq_eq_one_iff.1 hsign2 with rfl | rfl <;> norm_num, mul_one]
                calc |t1 - t0| * |cos (psi s0)| ≤ |t1 - t0| * 1 :=
                      mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
                  _ ≤ 3 := by linarith
              rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
              · have hRo : Rout = 6 * Rin := rfl; linarith [(abs_le.1 hdt).1]
              · have := alphaP_le_L0 hs0; have := cos_le_one (psi s0); have := cos_psi_nonneg s0
                have hRi : Rin = L0 + 10 := rfl; nlinarith [abs_lt.1 ht0, (abs_le.1 hdt).1]
              · have := alphaP_le_L0 hs0; have := cos_le_one (psi s0); have := cos_psi_nonneg s0
                have hRi : Rin = L0 + 10 := rfl; nlinarith [abs_lt.1 ht0, (abs_le.1 hdt).1]
            have hprof' : (sign * (√((y' 0 - c) ^ 2 + y' 1 ^ 2) - R), y' 2) = profOut (s0, t1) := by
              have hy0 : y 0 - c = ρ * u0 := (mul_div_cancel₀ _ hρ_pos.ne').symm
              have hy1 : y 1 = ρ * u1 := (mul_div_cancel₀ _ hρ_pos.ne').symm
              have hsq : (y' 0 - c) ^ 2 + y' 1 ^ 2 = (ρ + (t1 - t0) * sign * cos (psi s0)) ^ 2 := by
                simp only [y', ν, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                  WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
                calc (y 0 + (t1 - t0) * (sign * cos (psi s0) * u0) - c) ^ 2 +
                      (y 1 + (t1 - t0) * (sign * cos (psi s0) * u1)) ^ 2
                    = ((y 0 - c) + (t1 - t0) * sign * cos (psi s0) * u0) ^ 2 +
                      (y 1 + (t1 - t0) * sign * cos (psi s0) * u1) ^ 2 := by ring
                  _ = (ρ + (t1 - t0) * sign * cos (psi s0)) ^ 2 * (u0 ^ 2 + u1 ^ 2) := by
                      rw [hy0, hy1]; ring
                  _ = _ := by rw [hu, mul_one]
              have hf := congrArg Prod.fst hprof0; have hz := congrArg Prod.snd hprof0
              simp only [profOut] at hf hz
              ext
              · simp only [hsq, sqrt_sq hρ', profOut]
                calc sign * (ρ + (t1 - t0) * sign * cos (psi s0) - R)
                    = sign * (ρ - R) + sign ^ 2 * (t1 - t0) * cos (psi s0) := by ring
                  _ = alphaP s0 + t1 * cos (psi s0) := by rw [hf, hsign2]; ring
              · simp only [y', ν, profOut, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                  WithLp.equiv_symm_apply, Matrix.cons_val]
                change y 2 + (t1 - t0) * sin (psi s0) = betaP s0 + t1 * sin (psi s0); linarith
            refine ⟨y', ?_, ?_⟩
            · rw [infDist_Sigma2_of_profOut hcase
                (show |s0| < L0 + 10 by rw [abs_lt]; exact ⟨by linarith [hs0.1], by linarith [hs0.2]⟩)
                (by linarith [ht1_abs, hlam1] : |t1| < 3) hprof', ht1_abs]
            · simp only [y', dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hν, mul_one,
                Real.norm_eq_abs, t1]
              rw [show t0 / Q - t0 = -((1 - 1 / Q) * t0) by ring, abs_neg, abs_mul, ← hd_t0]
          by_cases hb1 : Rout ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2
          · exact hrim_ray 0 Rout 1 (Or.inl ⟨rfl, rfl, rfl⟩)
              (by simpa using sub_nonneg.2 (le_sqrt_of_sq_le hb1))
          · by_cases hb2 : (y 0 - Chole) ^ 2 + y 1 ^ 2 ≤ Rin ^ 2
            · refine hrim_ray Chole Rin (-1) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_
              have : √((y 0 - Chole) ^ 2 + y 1 ^ 2) ≤ Rin := by
                rw [← sqrt_sq (by linarith [Rin_ge] : 0 ≤ Rin)]; exact sqrt_le_sqrt hb2
              linarith
            · by_cases hb3 : (y 0 + Chole) ^ 2 + y 1 ^ 2 ≤ Rin ^ 2
              · refine hrim_ray (-Chole) Rin (-1) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) ?_
                have : √((y 0 - -Chole) ^ 2 + y 1 ^ 2) ≤ Rin := by
                  rw [← sqrt_sq (by linarith [Rin_ge] : 0 ≤ Rin)]
                  exact sqrt_le_sqrt (by simpa [sub_neg_eq_add] using hb3)
                linarith
              · have hyD : (y 0, y 1) ∈ plateD :=
                  ⟨(not_le.1 hb1).le, (not_le.1 hb2).le, (not_le.1 hb3).le⟩
                have hm := infDist_Sigma2_on_plateD hyD hd_lt
                have hH : 8 ≤ H0 := H0_gt
                have hplate_ray : ∀ z0 : ℝ, (z0 = H0 ∨ z0 = -H0) → d = |y 2 - z0| →
                    ∃ y' : Euclidean 3, infDist y' Sigma2 = d / Q ∧ dist y y' = |1 - 1 / Q| * d := by
                  intro z0 hz0 hdz
                  set t0 := y 2 - z0
                  let y' : Euclidean 3 := y + (t0 / Q - t0) • EuclideanSpace.single 2 (1 : ℝ)
                  have hy'2 : y' 2 - z0 = t0 / Q := by simp [y', t0]; ring
                  have ht1_le : |t0 / Q| ≤ 1 := by
                    rwa [abs_div, ← hdz, abs_of_pos hQp]
                  have hqd : infDist y' Sigma2 < 3 := by
                    let q0 : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![y 0, y 1, z0]
                    have hq0S : q0 ∈ Sigma2 := hz0.elim
                      (fun h => Or.inl (Or.inl (Or.inl (Or.inl ⟨hyD, h⟩))))
                      (fun h => Or.inl (Or.inl (Or.inl (Or.inr ⟨hyD, h⟩))))
                    refine lt_of_le_of_lt (infDist_le_dist_of_mem hq0S) ?_
                    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
                    simp only [y', q0, Real.dist_eq, PiLp.add_apply,
                      PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
                      Matrix.cons_val_one, Matrix.cons_val]
                    have heq2 : y 2 + (t0 / Q - t0) - z0 = t0 / Q := by simp only [t0]; ring
                    simpa [heq2, sqrt_sq_eq_abs] using lt_of_le_of_lt ht1_le (by norm_num : (1 : ℝ) < 3)
                  refine ⟨y', ?_, ?_⟩
                  · rw [infDist_Sigma2_on_plateD (by simpa [y'] using hyD) hqd]
                    rcases hz0 with rfl | rfl
                    · have hH : 8 ≤ H0 := H0_gt
                      have hy2 : y' 2 = H0 + t0 / Q := by linarith
                      have hml : |y' 2 - H0| ≤ |y' 2 + H0| := by
                        rw [hy2, add_sub_cancel_left,
                          abs_of_pos (show 0 < H0 + t0 / Q + H0 by linarith [(abs_le.1 ht1_le).1])]
                        linarith [(abs_le.1 ht1_le).1, (abs_le.1 ht1_le).2]
                      rw [min_eq_left hml, hy'2, abs_div, ← hdz, abs_of_pos hQp]
                    · have hH : 8 ≤ H0 := H0_gt
                      have hy2 : y' 2 = -H0 + t0 / Q := by linarith
                      have hmr : |y' 2 + H0| ≤ |y' 2 - H0| := by
                        rw [hy2, show -H0 + t0 / Q + H0 = t0 / Q by ring,
                          abs_of_neg (show -H0 + t0 / Q - H0 < 0 by linarith [(abs_le.1 ht1_le).2])]
                        linarith [(abs_le.1 ht1_le).1, (abs_le.1 ht1_le).2]
                      rw [min_eq_right hmr, show y' 2 + H0 = y' 2 - -H0 by ring, hy'2,
                        abs_div, ← hdz, abs_of_pos hQp]
                  · simp only [y', dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
                      PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
                    rw [show t0 / Q - t0 = -((1 - 1 / Q) * t0) by ring, abs_neg, abs_mul, ← hdz]
                rcases le_total |y 2 - H0| |y 2 + H0| with hle | hle
                · exact hplate_ray H0 (Or.inl rfl) (by rwa [min_eq_left hle] at hm)
                · exact hplate_ray (-H0) (Or.inr rfl)
                    (by rw [sub_neg_eq_add]; rwa [min_eq_right hle] at hm)
      obtain ⟨y', hinf', hdyy'⟩ := hex_y'
      let z : Euclidean 4 := equiv31 (y', x 3 / Q)
      have hzM : z ∈ M1 := by
        simp only [M1, mem_ofPred_eq, z, ContinuousLinearEquiv.symm_apply_apply]
        have h3z : (equiv31 (y', x 3 / Q)) 3 = x 3 / Q := rfl
        rw [h3z, hinf']; field_simp [hQp.ne']
        exact (sq_sqrt (add_nonneg (sq_nonneg d) (sq_nonneg (x 3)))).symm
      have hdz : dist x z = |Q - 1| := by
        have h4 : dist x z ^ 2 = dist y y' ^ 2 + (x 3 - x 3 / Q) ^ 2 := by
          rw [EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Fin.sum_univ_four, Fin.sum_univ_three]
          simp only [Real.dist_eq, sq_abs]; rfl
        have hsub3 : x 3 - x 3 / Q = (1 - 1 / Q) * x 3 := by ring
        have hsum : dist x z ^ 2 = (Q - 1) ^ 2 := by
          rw [h4, hdyy', hsub3]
          calc (|1 - 1 / Q| * d) ^ 2 + ((1 - 1 / Q) * x 3) ^ 2
              = (1 - 1 / Q) ^ 2 * (d ^ 2 + x 3 ^ 2) := by rw [mul_pow, sq_abs]; ring
            _ = (1 - 1 / Q) ^ 2 * Q ^ 2 := by rw [sq_sqrt (by positivity)]
            _ = ((1 - 1 / Q) * Q) ^ 2 := by ring
            _ = (Q - 1) ^ 2 := by field_simp [hQp.ne']
        rw [← sqrt_sq dist_nonneg, hsum, sqrt_sq_eq_abs]
      exact lt_of_le_of_lt (infDist_le_dist_of_mem hzM) (hdz ▸ habs)

/-! #### Exact 4D Weyl tube volume `Vol₄(T₄(Σ₂, u)) = π A₁ u² - π² u⁴` for `u ∈ (0, 3)` -/

/-- Total surface area `A₁` of the 2-holed pancake `Σ₂ ⊂ ℝ³`. -/
noncomputable def areaSigma2 : ℝ :=
  2 * volume.real plateDo +
    2 * π * (∫ s in (-L0)..L0, (Rout + alphaP s)) +
    2 * (2 * π * (∫ s in (-L0)..L0, (Rin - alphaP s)))

lemma areaSigma2_gt : 2000 * π < areaSigma2 := by
  have hp := volume_real_plateDo_gt
  have hc1 : Continuous (fun s => Rout + alphaP s) := continuous_const.add contDiff_alphaP.continuous
  have hc2 : Continuous (fun s => Rin - alphaP s) := continuous_const.sub contDiff_alphaP.continuous
  have h1 : 0 ≤ ∫ s in (-L0)..L0, (Rout + alphaP s) :=
    intervalIntegral.integral_nonneg (by linarith [L0_pos]) fun s hs => by
      have : 0 ≤ alphaP s := by
        rcases eq_or_lt_of_le hs.1 with rfl | ha
        · simp [alphaP_of_le le_rfl]
        · rcases eq_or_lt_of_le hs.2 with rfl | hb
          · simp [alphaP_of_ge le_rfl]
          · exact (alphaP_pos ⟨ha, hb⟩).le
      unfold Rout; linarith [Rin_ge]
  have h2 : 0 ≤ ∫ s in (-L0)..L0, (Rin - alphaP s) :=
    intervalIntegral.integral_nonneg (by linarith [L0_pos]) fun s hs => by
      unfold Rin; linarith [alphaP_le_L0 hs]
  unfold areaSigma2
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) pi_pos.le) h1,
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) pi_pos.le) h2]

/-- The three elementary semicircle moments: `∫_{-u}^u 2√(u²-t²) = π u²`, `∫_{-u}^u 2t√(u²-t²) = 0`,
and `∫_{-u}^u 2t²√(u²-t²) = π/4 * u⁴` for `0 < u`. -/
lemma semicircle_moments (u : ℝ) (hu : 0 < u) :
    (∫ t in (-u)..u, 2 * √(u ^ 2 - t ^ 2) = π * u ^ 2) ∧
    (∫ t in (-u)..u, t * (2 * √(u ^ 2 - t ^ 2)) = 0) ∧
    (∫ t in (-u)..u, t ^ 2 * (2 * √(u ^ 2 - t ^ 2)) = π / 4 * u ^ 4) := by
  -- Substitute `t = u * sin θ`, `θ ∈ [-π/2, π/2]` for both 0th and 2nd moments!
  have hsub0 := intervalIntegral.integral_deriv_smul_comp (a := -(π / 2)) (b := π / 2)
    (f := fun θ => u * sin θ) (f' := fun θ => u * cos θ)
    (g := fun t => 2 * √(u ^ 2 - t ^ 2))
    (fun θ _ => by simpa using (hasDerivAt_sin θ).const_mul u)
    (by fun_prop) (by fun_prop)
  have hsub2 := intervalIntegral.integral_deriv_smul_comp (a := -(π / 2)) (b := π / 2)
    (f := fun θ => u * sin θ) (f' := fun θ => u * cos θ)
    (g := fun t => t ^ 2 * (2 * √(u ^ 2 - t ^ 2)))
    (fun θ _ => by simpa using (hasDerivAt_sin θ).const_mul u)
    (by fun_prop) (by fun_prop)
  simp only [sin_neg, sin_pi_div_two, mul_one, mul_neg, smul_eq_mul, Function.comp_apply] at hsub0 hsub2
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsub0]
    have hcg : ∫ θ in (-(π / 2))..(π / 2), u * cos θ * (2 * √(u ^ 2 - (u * sin θ) ^ 2)) =
        ∫ θ in (-(π / 2))..(π / 2), u ^ 2 * (1 + cos (2 * θ)) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
      have hsq : u ^ 2 - (u * sin θ) ^ 2 = (u * cos θ) ^ 2 := by
        have := cos_sq_add_sin_sq θ; nlinarith
      rw [hsq, sqrt_sq (mul_nonneg hu.le (cos_nonneg_of_mem_Icc hθ))]
      have h2c : 2 * cos θ ^ 2 = 1 + cos (2 * θ) := by rw [cos_two_mul]; ring
      linear_combination u ^ 2 * h2c
    rw [hcg]
    let F0 : ℝ → ℝ := fun θ => u ^ 2 * (θ + sin (2 * θ) / 2)
    have hF0 : ∀ θ ∈ Set.uIcc (-(π / 2)) (π / 2), HasDerivAt F0 (u ^ 2 * (1 + cos (2 * θ))) θ := by
      intro θ _
      have h2 : HasDerivAt (fun x => sin (2 * x)) (2 * cos (2 * θ)) θ :=
        ((hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).congr_deriv (by ring)
      exact (((hasDerivAt_id θ).add (h2.div_const 2)).const_mul (u ^ 2)).congr_deriv (by ring)
    have hc0 : Continuous (fun θ => u ^ 2 * (1 + cos (2 * θ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF0 (hc0.intervalIntegrable _ _)]
    simp only [F0, show 2 * (π / 2) = π by ring, show 2 * -(π / 2) = -π by ring, sin_pi, sin_neg]
    ring
  · have h := intervalIntegral.integral_comp_neg (fun t => t * (2 * √(u ^ 2 - t ^ 2))) (a := -u) (b := u)
    simp only [neg_neg, neg_sq, neg_mul] at h
    rw [intervalIntegral.integral_neg] at h; linarith
  · rw [← hsub2]
    have hcg : ∫ θ in (-(π / 2))..(π / 2),
          u * cos θ * ((u * sin θ) ^ 2 * (2 * √(u ^ 2 - (u * sin θ) ^ 2))) =
        ∫ θ in (-(π / 2))..(π / 2), u ^ 4 / 4 * (1 - cos (4 * θ)) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
      have hsq : u ^ 2 - (u * sin θ) ^ 2 = (u * cos θ) ^ 2 := by
        have := cos_sq_add_sin_sq θ; nlinarith
      rw [hsq, sqrt_sq (mul_nonneg hu.le (cos_nonneg_of_mem_Icc hθ))]
      have h4 : 2 * sin θ ^ 2 * cos θ ^ 2 = (1 - cos (4 * θ)) / 4 := by
        have hs2 : sin (2 * θ) ^ 2 = 4 * sin θ ^ 2 * cos θ ^ 2 := by rw [sin_two_mul]; ring
        have hc4 : cos (4 * θ) = cos (2 * θ) ^ 2 - sin (2 * θ) ^ 2 := by
          rw [show 4 * θ = 2 * (2 * θ) by ring, cos_two_mul']
        have hcs := cos_sq_add_sin_sq (2 * θ)
        linarith
      linear_combination u ^ 4 * h4
    rw [hcg]
    let F2 : ℝ → ℝ := fun θ => u ^ 4 / 4 * (θ - sin (4 * θ) / 4)
    have hF2 : ∀ θ ∈ Set.uIcc (-(π / 2)) (π / 2),
        HasDerivAt F2 (u ^ 4 / 4 * (1 - cos (4 * θ))) θ := by
      intro θ _
      have h4 : HasDerivAt (fun x => sin (4 * x)) (4 * cos (4 * θ)) θ :=
        ((hasDerivAt_sin (4 * θ)).comp θ ((hasDerivAt_id θ).const_mul 4)).congr_deriv (by ring)
      exact (((hasDerivAt_id θ).sub (h4.div_const 4)).const_mul (u ^ 4 / 4)).congr_deriv (by ring)
    have hc2 : Continuous (fun θ => u ^ 4 / 4 * (1 - cos (4 * θ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF2 (hc2.intervalIntegrable _ _)]
    simp only [F2, show 4 * (π / 2) = 2 * π by ring, show 4 * -(π / 2) = -(2 * π) by ring,
      sin_two_pi, sin_neg]
    ring

def tube4Sigma2 (u : ℝ) : Set (Euclidean 4) :=
  {x | infDist (equiv31.symm x).1 Sigma2 ^ 2 + x 3 ^ 2 < u ^ 2}

lemma volume_tube4Sigma2 (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 3) :
    volume (tube4Sigma2 u) = ENNReal.ofReal (π * areaSigma2 * u ^ 2 - π ^ 2 * u ^ 4) := by
  have hu0 : 0 < u := hu.1
  have hu3 : u < 3 := hu.2
  -- Push forward to `(q, (z, w)) ∈ (ℝ × ℝ) × (ℝ × ℝ)` via `euc4To22`!
  let d3 : (ℝ × ℝ) × ℝ → ℝ :=
    fun p => infDist ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![p.1.1, p.1.2, p.2]) Sigma2
  have hd3c : Continuous d3 :=
    (continuous_infDist_pt Sigma2).comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd))
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | d3 (p.1, p.2.1) ^ 2 + p.2.2 ^ 2 < u ^ 2}
  have hSm : MeasurableSet S :=
    (isOpen_lt (((hd3c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).pow 2).add
      ((continuous_snd.comp continuous_snd).pow 2)) continuous_const).measurableSet
  have hpre : tube4Sigma2 u = euc4To22 ⁻¹' S := by
    ext x
    have heq : (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x 0, x 1, x 2] = (equiv31.symm x).1 := by
      ext i; fin_cases i <;> rfl
    change infDist (equiv31.symm x).1 Sigma2 ^ 2 + x 3 ^ 2 < u ^ 2 ↔
      d3 ((x 0, x 1), x 2) ^ 2 + x 3 ^ 2 < u ^ 2
    simp only [d3, heq]
  rw [hpre, measurePreserving_euc4To22.measure_preimage hSm.nullMeasurableSet]
  -- Partition `ℝ × ℝ` (up to the 3 measure-zero boundary circles) into 4 disjoint open sets:
  -- `plateDo`, `Zout = {ρ₀ > Rout}`, `Zh1 = {ρ_{Chole} < Rin}`, `Zh2 = {ρ_{-Chole} < Rin}`!
  let Zout : Set (ℝ × ℝ) := {q | Rout ^ 2 < q.1 ^ 2 + q.2 ^ 2}
  let Zh (c : ℝ) : Set (ℝ × ℝ) := {q | (q.1 - c) ^ 2 + q.2 ^ 2 < Rin ^ 2}
  let Zbd : Set (ℝ × ℝ) :=
    {q | (q.1 - 0) ^ 2 + q.2 ^ 2 = Rout ^ 2} ∪
      {q | (q.1 - Chole) ^ 2 + q.2 ^ 2 = Rin ^ 2} ∪
      {q | (q.1 - -Chole) ^ 2 + q.2 ^ 2 = Rin ^ 2}
  have hZbd0 : volume Zbd = 0 := by
    refine measure_union_null (measure_union_null ?_ ?_) ?_
    · exact volume_circle_r2 0 Rout
    · exact volume_circle_r2 Chole Rin
    · exact volume_circle_r2 (-Chole) Rin
  have hbd_prod0 : volume (S ∩ (Zbd ×ˢ univ)) = 0 :=
    measure_mono_null inter_subset_right (by
      rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), Measure.prod_prod, hZbd0, zero_mul])
  have hR : 34 ≤ Rin := Rin_ge
  have hdisj_out_h : ∀ c : ℝ, |c| = Chole → Disjoint Zout (Zh c) := by
    intro c hc; rw [Set.disjoint_left]; intro q h1 h2
    change Rout ^ 2 < q.1 ^ 2 + q.2 ^ 2 at h1
    change (q.1 - c) ^ 2 + q.2 ^ 2 < Rin ^ 2 at h2
    have hqc : |q.1 - c| < Rin := abs_lt.2 (by
      have h := abs_lt.1 (sq_lt_sq.1 (show (q.1 - c) ^ 2 < Rin ^ 2 by nlinarith [sq_nonneg q.2]))
      rwa [abs_of_pos (by linarith)] at h)
    have hc' : |c| ≤ 3 * Rin := by rw [hc, Chole]
    have hq1 : |q.1| < 4 * Rin := abs_lt.2 ⟨by linarith [(abs_lt.1 hqc).1, (abs_le.1 hc').1], by linarith [(abs_lt.1 hqc).2, (abs_le.1 hc').2]⟩
    unfold Rout at h1; nlinarith [abs_lt.1 hq1]
  have hdisj_h12 : Disjoint (Zh Chole) (Zh (-Chole)) := by
    rw [Set.disjoint_left]; intro q h1 h2
    change (q.1 - Chole) ^ 2 + q.2 ^ 2 < Rin ^ 2 at h1
    change (q.1 - -Chole) ^ 2 + q.2 ^ 2 < Rin ^ 2 at h2
    unfold Chole at h1 h2; nlinarith [sq_nonneg q.2]
  let S_of (Z : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × (ℝ × ℝ)) := S ∩ (Z ×ˢ univ)
  have hSm_of : ∀ {Z : Set (ℝ × ℝ)}, IsOpen Z → MeasurableSet (S_of Z) :=
    fun hZ => hSm.inter (hZ.prod isOpen_univ).measurableSet
  have hZout_o : IsOpen Zout := isOpen_lt continuous_const (by fun_prop)
  have hZh_o : ∀ c, IsOpen (Zh c) := fun c => isOpen_lt (by fun_prop) continuous_const
  have hcover : S = (((S_of plateDo ∪ S_of Zout) ∪ S_of (Zh Chole)) ∪ S_of (Zh (-Chole))) ∪
      (S ∩ (Zbd ×ˢ univ)) := by
    ext p; constructor
    · intro hp
      rcases lt_trichotomy (p.1.1 ^ 2 + p.1.2 ^ 2) (Rout ^ 2) with h1 | h1 | h1
      · rcases lt_trichotomy ((p.1.1 - Chole) ^ 2 + p.1.2 ^ 2) (Rin ^ 2) with h2 | h2 | h2
        · exact Or.inl (Or.inl (Or.inr ⟨hp, h2, trivial⟩))
        · exact Or.inr ⟨hp, Or.inl (Or.inr h2), trivial⟩
        · rcases lt_trichotomy ((p.1.1 + Chole) ^ 2 + p.1.2 ^ 2) (Rin ^ 2) with h3 | h3 | h3
          · exact Or.inl (Or.inr ⟨hp, by simpa [Zh, sub_neg_eq_add] using h3, trivial⟩)
          · exact Or.inr ⟨hp, Or.inr (by simpa [sub_neg_eq_add] using h3), trivial⟩
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, ⟨h1, h2, h3⟩, trivial⟩)))
      · exact Or.inr ⟨hp, Or.inl (Or.inl (by simpa using h1)), trivial⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h1, trivial⟩)))
    · rintro ((((h | h) | h) | h) | h) <;> exact h.1
  have hdisj_lift : ∀ {A B : Set (ℝ × ℝ)}, Disjoint A B → Disjoint (S_of A) (S_of B) := by
    intro A B h; rw [Set.disjoint_left] at h ⊢; exact fun p h1 h2 => h h1.2.1 h2.2.1
  have hd1 : Disjoint (S_of plateDo) (S_of Zout) :=
    hdisj_lift (Set.disjoint_left.2 fun q h1 (h2 : Rout ^ 2 < _) => not_lt.2 h1.1.le h2)
  have hd2 : Disjoint (S_of plateDo ∪ S_of Zout) (S_of (Zh Chole)) :=
    Disjoint.union_left
      (hdisj_lift (Set.disjoint_left.2 fun q h1 (h2 : _ < Rin ^ 2) => not_lt.2 h1.2.1.le h2))
      (hdisj_lift (hdisj_out_h Chole (abs_of_pos (by unfold Chole; linarith))))
  have hd3' : Disjoint ((S_of plateDo ∪ S_of Zout) ∪ S_of (Zh Chole)) (S_of (Zh (-Chole))) :=
    Disjoint.union_left
      (Disjoint.union_left
        (hdisj_lift (Set.disjoint_left.2 fun q h1 (h2 : _ < Rin ^ 2) =>
          not_lt.2 h1.2.2.le (by simpa [sub_neg_eq_add] using h2)))
        (hdisj_lift (hdisj_out_h (-Chole) (by rw [abs_neg]; exact abs_of_pos (by unfold Chole; linarith)))))
      (hdisj_lift hdisj_h12)
  have hvol_split : volume S =
      volume (S_of plateDo) + volume (S_of Zout) +
        volume (S_of (Zh Chole)) + volume (S_of (Zh (-Chole))) := by
    have hle : volume S ≤ volume (((S_of plateDo ∪ S_of Zout) ∪ S_of (Zh Chole)) ∪ S_of (Zh (-Chole))) := by
      conv_lhs => rw [hcover]
      exact (measure_union_le _ _).trans (by rw [hbd_prod0, add_zero])
    have hge : volume (((S_of plateDo ∪ S_of Zout) ∪ S_of (Zh Chole)) ∪ S_of (Zh (-Chole))) ≤ volume S :=
      measure_mono (fun p hp => hcover.symm ▸ Or.inl hp)
    rw [le_antisymm hle hge,
      measure_union hd3' (hSm_of (hZh_o (-Chole))),
      measure_union hd2 (hSm_of (hZh_o Chole)),
      measure_union hd1 (hSm_of hZout_o)]
  -- 1) Flat top + bottom contribution `volume (S_of plateDo) = ENNReal.ofReal (2 * π * vol(plateDo) * u^2)`
  have hvol_plate : volume (S_of plateDo) =
      ENNReal.ofReal (π * (2 * volume.real plateDo) * u ^ 2) := by
    let Dtop : Set (ℝ × ℝ) := {zw | (zw.1 - H0) ^ 2 + zw.2 ^ 2 < u ^ 2}
    let Dbot : Set (ℝ × ℝ) := {zw | (zw.1 + H0) ^ 2 + zw.2 ^ 2 < u ^ 2}
    have hprod_eq : S_of plateDo = plateDo ×ˢ (Dtop ∪ Dbot) := by
      ext ⟨q, z, w⟩
      simp only [S_of, S, mem_inter_iff, mem_prod, mem_univ, and_true, mem_ofPred_eq,
        mem_union, Dtop, Dbot]
      constructor
      · rintro ⟨hlt, hq⟩
        refine ⟨hq, ?_⟩
        have hdlt : d3 (q, z) < 3 := by
          have : d3 (q, z) < u := by
            rw [← sqrt_sq (show 0 ≤ d3 (q, z) from infDist_nonneg), ← sqrt_sq hu0.le]
            exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_nonneg w])
          linarith
        have hm : d3 (q, z) = min |z - H0| |z + H0| :=
          infDist_Sigma2_on_plateD ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩ hdlt
        rw [hm] at hlt
        rcases le_total |z - H0| |z + H0| with h | h
        · rw [min_eq_left h, sq_abs] at hlt; exact Or.inl hlt
        · rw [min_eq_right h, sq_abs] at hlt; exact Or.inr hlt
      · rintro ⟨hq, h1 | h2⟩
        · refine ⟨?_, hq⟩
          have hdle : d3 (q, z) ≤ |z - H0| := by
            let q0 : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![q.1, q.2, H0]
            have hq0 : q0 ∈ Sigma2 := Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩, rfl⟩)))
            refine (infDist_le_dist_of_mem hq0).trans_eq ?_
            rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]; simp [q0, Real.dist_eq, sqrt_sq_eq_abs]
          have : d3 (q, z) ^ 2 ≤ (z - H0) ^ 2 := by
            rw [← sq_abs (z - H0)]; exact pow_le_pow_left₀ infDist_nonneg hdle 2
          linarith
        · refine ⟨?_, hq⟩
          have hdle : d3 (q, z) ≤ |z + H0| := by
            let q0 : Euclidean 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![q.1, q.2, -H0]
            have hq0 : q0 ∈ Sigma2 := Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩, rfl⟩)))
            refine (infDist_le_dist_of_mem hq0).trans_eq ?_
            rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
            simp [q0, Real.dist_eq, sub_neg_eq_add, sqrt_sq_eq_abs]
          have : d3 (q, z) ^ 2 ≤ (z + H0) ^ 2 := by
            rw [← sq_abs (z + H0)]; exact pow_le_pow_left₀ infDist_nonneg hdle 2
          linarith
    have hdisj_tb : Disjoint Dtop Dbot := Set.disjoint_left.2 fun zw h1 h2 => by
        rcases zw with ⟨z, w⟩
        change (z - H0) ^ 2 + w ^ 2 < u ^ 2 at h1
        change (z + H0) ^ 2 + w ^ 2 < u ^ 2 at h2
        have hH : 8 ≤ H0 := H0_gt
        have ha : |z - H0| < 3 := abs_lt.2 ⟨by nlinarith [sq_nonneg w], by nlinarith [sq_nonneg w]⟩
        have hb : |z + H0| < 3 := abs_lt.2 ⟨by nlinarith [sq_nonneg w], by nlinarith [sq_nonneg w]⟩
        linarith [abs_lt.1 ha, abs_lt.1 hb]
    have hdisk : ∀ z0 : ℝ, volume {zw : ℝ × ℝ | (zw.1 - z0) ^ 2 + zw.2 ^ 2 < u ^ 2} =
        ENNReal.ofReal (π * u ^ 2) := by
      intro z0
      let D0 : Set (ℝ × ℝ) := {zw | -1 < zw.1 ^ 2 + zw.2 ^ 2 ∧ zw.1 ^ 2 + zw.2 ^ 2 < u ^ 2}
      have hp : {zw : ℝ × ℝ | (zw.1 - z0) ^ 2 + zw.2 ^ 2 < u ^ 2} =
          (fun zw : ℝ × ℝ => zw - (z0, 0)) ⁻¹' D0 := by
        ext zw; simp only [D0, mem_preimage, mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub, sub_zero]
        exact ⟨fun h => ⟨by nlinarith [sq_nonneg (zw.1 - z0), sq_nonneg zw.2], h⟩, fun h => h.2⟩
      have hm : MeasurableSet D0 :=
        ((isOpen_lt (g := fun zw : ℝ × ℝ => zw.1 ^ 2 + zw.2 ^ 2) continuous_const (by fun_prop)).inter
          (isOpen_lt (f := fun zw : ℝ × ℝ => zw.1 ^ 2 + zw.2 ^ 2) (by fun_prop) continuous_const)).measurableSet
      rw [hp, (measurePreserving_sub_right volume (z0, (0 : ℝ))).measure_preimage hm.nullMeasurableSet,
        volume_annulus_r2, max_eq_right (by positivity), max_eq_left (by norm_num), sub_zero]
    rw [hprod_eq, Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), Measure.prod_prod,
      measure_union hdisj_tb (isOpen_lt (by fun_prop) continuous_const).measurableSet,
      hdisk H0, show Dbot = {zw : ℝ × ℝ | (zw.1 - -H0) ^ 2 + zw.2 ^ 2 < u ^ 2} by
        ext zw; simp [Dbot, sub_neg_eq_add], hdisk (-H0),
      ← ENNReal.ofReal_toReal volume_plateDo_finite, ← Measure.real,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul measureReal_nonneg]
    congr 1; ring
  -- 2) Unified rim-zone formula for `(c, R, sign, Z)`:
  --    `volume (S_of Z) = ENNReal.ofReal (π * (2 * π * ∫_{-L0}^{L0} (R + sign * α s)) * u^2 + sign * π^2 * u^4)`!
  have hvol_rim : ∀ (c R sign : ℝ) (Z : Set (ℝ × ℝ)),
      ((c = 0 ∧ R = Rout ∧ sign = 1 ∧ Z = Zout) ∨
        (c = Chole ∧ R = Rin ∧ sign = -1 ∧ Z = Zh Chole) ∨
        (c = -Chole ∧ R = Rin ∧ sign = -1 ∧ Z = Zh (-Chole))) →
      volume (S_of Z) = ENNReal.ofReal
        (π * (2 * π * (∫ s in (-L0)..L0, (R + sign * alphaP s))) * u ^ 2 +
          sign * π ^ 2 * u ^ 4) := by
    intro c R sign Z hcase
    have hcase3 : (c = 0 ∧ R = Rout ∧ sign = 1) ∨
        (c = Chole ∧ R = Rin ∧ sign = -1) ∨ (c = -Chole ∧ R = Rin ∧ sign = -1) := by
      rcases hcase with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    have hsign2 : sign ^ 2 = 1 := by
      rcases hcase3 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
    have hZo : IsOpen Z := by
      rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact hZout_o
      · exact hZh_o Chole
      · exact hZh_o (-Chole)
    have hZ_iff : ∀ q : ℝ × ℝ, q ∈ Z ↔ 0 < sign * (√((q.1 - c) ^ 2 + q.2 ^ 2) - R) := by
      intro q
      rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · simp only [Zout, mem_ofPred_eq, sub_zero, one_mul, sub_pos]
        have hRo : 0 ≤ Rout := by unfold Rout; linarith
        exact ⟨fun h => by rw [← sqrt_sq hRo]; exact sqrt_lt_sqrt (sq_nonneg _) h,
          fun h => by calc Rout ^ 2 < (√(q.1 ^ 2 + q.2 ^ 2)) ^ 2 := sq_lt_sq' (by linarith) h
                        _ = _ := sq_sqrt (by positivity)⟩
      · simp only [Zh, mem_ofPred_eq, neg_one_mul, neg_sub, sub_pos]
        exact ⟨fun h => by rw [← sqrt_sq (by linarith : 0 ≤ Rin)]; exact sqrt_lt_sqrt (by positivity) h,
          fun h => by calc _ = (√((q.1 - Chole) ^ 2 + q.2 ^ 2)) ^ 2 := (sq_sqrt (by positivity)).symm
                        _ < Rin ^ 2 := sq_lt_sq' (by linarith [sqrt_nonneg ((q.1 - Chole) ^ 2 + q.2 ^ 2)]) h⟩
      · simp only [Zh, mem_ofPred_eq, neg_one_mul, neg_sub, sub_pos]
        exact ⟨fun h => by rw [← sqrt_sq (by linarith : 0 ≤ Rin)]; exact sqrt_lt_sqrt (by positivity) h,
          fun h => by calc _ = (√((q.1 - -Chole) ^ 2 + q.2 ^ 2)) ^ 2 := (sq_sqrt (by positivity)).symm
                        _ < Rin ^ 2 := sq_lt_sq' (by linarith [sqrt_nonneg ((q.1 - -Chole) ^ 2 + q.2 ^ 2)]) h⟩
    -- Integrate out `w = p.2.2` first!
    let Dom : Set (ℝ × ℝ) := Ioo (-L0) L0 ×ˢ Ioo (-u) u
    let Φ : ℝ × ℝ → ℝ × ℝ := fun st => (R + sign * (profOut st).1, (profOut st).2)
    have hΦ_pos : ∀ st ∈ Dom, 0 < (Φ st).1 := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      have htu : |t| < 3 := by rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rcases hcase3 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · have := alphaP_add_t_cos_pos hs htu.le; simp only [Φ, profOut, Rout, one_mul]; linarith [Rin_ge]
      · have := alphaP_le_L0 ⟨hs.1.le, hs.2.le⟩; have := cos_le_one (psi s); have := cos_psi_nonneg s
        simp only [Φ, profOut, Rin]; nlinarith [abs_lt.1 htu]
      · have := alphaP_le_L0 ⟨hs.1.le, hs.2.le⟩; have := cos_le_one (psi s); have := cos_psi_nonneg s
        simp only [Φ, profOut, Rin]; nlinarith [abs_lt.1 htu]
    have hΦ_inj : InjOn Φ Dom := by
      intro p1 hp1 p2 hp2 heq
      apply injOn_profOut ⟨trivial, by linarith [hp1.2.1], by linarith [hp1.2.2]⟩
        ⟨trivial, by linarith [hp2.2.1], by linarith [hp2.2.2]⟩
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      simp only [Φ] at h1 h2
      have h1' : (profOut p1).1 = (profOut p2).1 := by
        have : sign * (profOut p1).1 = sign * (profOut p2).1 := by linarith
        calc (profOut p1).1 = sign ^ 2 * (profOut p1).1 := by rw [hsign2, one_mul]
          _ = sign * (sign * (profOut p2).1) := by rw [← this]; ring
          _ = sign ^ 2 * (profOut p2).1 := by ring
          _ = (profOut p2).1 := by rw [hsign2, one_mul]
      exact Prod.ext h1' h2
    -- Key slice equivalence: for any `(q, z)` with `q ∈ Z`,
    -- `d3 (q, z) < u ↔ (√((q.1 - c)^2 + q.2^2), z) ∈ Φ '' Dom`, and then `d3 (q, z) = |t|`!
    have hslice_eq : ∀ q z, (q ∈ Z ∧ d3 (q, z) < u) ↔
        (√((q.1 - c) ^ 2 + q.2 ^ 2), z) ∈ Φ '' Dom ∧
          (∃ st ∈ Dom, Φ st = (√((q.1 - c) ^ 2 + q.2 ^ 2), z) ∧ d3 (q, z) = |st.2|) := by
      intro q z
      set ρ := √((q.1 - c) ^ 2 + q.2 ^ 2)
      constructor
      · rintro ⟨hqZ, hdlt⟩
        have hzpos : 0 < sign * (ρ - R) := (hZ_iff q).1 hqZ
        obtain ⟨s, hs, t, htu, hprof⟩ :=
          exists_profOut_of_infDist_Sigma2_lt hcase3 hu0 hu3.le hzpos.le hdlt
        have hs_oo : s ∈ Ioo (-L0) L0 :=
          (profOut_pos_iff (by linarith : |t| < 3)).1 (hprof ▸ hzpos)
        have hst : (s, t) ∈ Dom := ⟨hs_oo, abs_lt.1 htu⟩
        have hΦeq : Φ (s, t) = (ρ, z) := by
          have h1 := congrArg Prod.fst hprof; have h2 := congrArg Prod.snd hprof
          ext
          · simp only [Φ, ← h1]
            calc R + sign * (sign * (ρ - R)) = R + sign ^ 2 * (ρ - R) := by ring
              _ = ρ := by rw [hsign2]; ring
          · exact h2.symm
        have hd_eq : d3 (q, z) = |t| := infDist_Sigma2_of_profOut (s := s) (t := t) hcase3
          (by rw [abs_lt]; exact ⟨by linarith [hs_oo.1], by linarith [hs_oo.2]⟩)
          (by linarith) (by simpa using hprof)
        exact ⟨⟨(s, t), hst, hΦeq⟩, ⟨(s, t), hst, hΦeq, hd_eq⟩⟩
      · rintro ⟨_, ⟨s, t⟩, ⟨hs, ht⟩, hΦeq, _⟩
        have hprof : (sign * (ρ - R), z) = profOut (s, t) := by
          have h1 := congrArg Prod.fst hΦeq; have h2 := congrArg Prod.snd hΦeq
          simp only [Φ] at h1 h2
          ext
          · calc sign * (ρ - R) = sign ^ 2 * (profOut (s, t)).1 := by rw [← h1]; ring
              _ = (profOut (s, t)).1 := by rw [hsign2, one_mul]
          · exact h2.symm
        have htu : |t| < u := abs_lt.2 ht
        have hqZ : q ∈ Z := (hZ_iff q).2 (by
          have hf := congrArg Prod.fst hprof; dsimp only [ρ] at hf
          rw [hf]; exact alphaP_add_t_cos_pos hs (by linarith))
        have hd_eq : d3 (q, z) = |t| := infDist_Sigma2_of_profOut (s := s) (t := t) hcase3
          (by rw [abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          (by linarith) (by simpa [ρ] using hprof)
        exact ⟨hqZ, hd_eq.symm ▸ htu⟩
    -- Define radial weight `W : ℝ × ℝ → ℝ≥0∞` vanishing off `Φ '' Dom`, equal to `ofReal (2 * √(u^2 - t^2))` at `Φ (s, t)`!
    classical
    let W : ℝ × ℝ → ℝ≥0∞ := fun rz =>
      if h : ∃ st ∈ Dom, Φ st = rz then
        ENNReal.ofReal (2 * √(u ^ 2 - (Classical.choose h).2 ^ 2))
      else 0
    have hW_val : ∀ st ∈ Dom, W (Φ st) = ENNReal.ofReal (2 * √(u ^ 2 - st.2 ^ 2)) := by
      intro st hst
      have hex : ∃ st' ∈ Dom, Φ st' = Φ st := ⟨st, hst, rfl⟩
      simp only [W, dif_pos hex]
      have hspec := Classical.choose_spec hex
      rw [hΦ_inj hspec.1 hst hspec.2]
    -- Show `W` is measurable (image `Φ '' Dom` is open & `W` matches continuous `2√(u^2 - d3((c+ρ,0),z)^2)` on `Φ '' Dom`)!
    have hW_alt : ∀ rz : ℝ × ℝ, W rz =
        (Φ '' Dom).indicator (fun p => ENNReal.ofReal (2 * √(u ^ 2 - d3 ((c + p.1, 0), p.2) ^ 2))) rz := by
      intro ⟨ρ, z⟩
      by_cases hm : (ρ, z) ∈ Φ '' Dom
      · rcases hm with ⟨st, hst, hst_eq⟩
        have hm' : Φ st ∈ Φ '' Dom := ⟨st, hst, rfl⟩
        rw [← hst_eq, hW_val st hst, indicator_of_mem hm']
        have hpos : 0 < (Φ st).1 := hΦ_pos st hst
        have hρc : √(((c + (Φ st).1) - c) ^ 2 + (0 : ℝ) ^ 2) = (Φ st).1 := by
          simp [sqrt_sq hpos.le]
        have hprof : (sign * ((Φ st).1 - R), (Φ st).2) = profOut st := by
          ext
          · simp only [Φ]; calc sign * (R + sign * (profOut st).1 - R)
                = sign ^ 2 * (profOut st).1 := by ring
              _ = _ := by rw [hsign2, one_mul]
          · rfl
        have hd_eq : d3 ((c + (Φ st).1, 0), (Φ st).2) = |st.2| :=
          infDist_Sigma2_of_profOut (s := st.1) (t := st.2) hcase3
            (by rw [abs_lt]; exact ⟨by linarith [hst.1.1], by linarith [hst.1.2]⟩)
            (by rw [abs_lt]; exact ⟨by linarith [hst.2.1], by linarith [hst.2.2]⟩)
            (by simpa [sqrt_sq hpos.le] using hprof)
        rw [hd_eq, sq_abs]
      · have hne : ¬ ∃ st ∈ Dom, Φ st = (ρ, z) := fun ⟨st, h1, h2⟩ => hm ⟨st, h1, h2⟩
        rw [show W (ρ, z) = 0 from dif_neg hne, indicator_of_notMem hm]
    have hΦ_meas_img : MeasurableSet (Φ '' Dom) := by
      let K : ℕ → Set (ℝ × ℝ) := fun n =>
        Icc (-L0 + 1 / ((n : ℝ) + 1)) (L0 - 1 / ((n : ℝ) + 1)) ×ˢ
          Icc (-u + 1 / ((n : ℝ) + 1)) (u - 1 / ((n : ℝ) + 1))
      have hDom_eq : Dom = ⋃ n, K n := by
        ext ⟨s, t⟩; simp only [Dom, K, mem_prod, mem_Ioo, mem_iUnion, mem_Icc]
        constructor
        · rintro ⟨⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩
          set δ := min (min (s + L0) (L0 - s)) (min (t + u) (u - t))
          have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith))
            (lt_min (by linarith) (by linarith))
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
          have h1 : 1 / ((n : ℝ) + 1) < s + L0 :=
            hn.trans_le ((min_le_left _ _).trans (min_le_left _ _))
          have h2 : 1 / ((n : ℝ) + 1) < L0 - s :=
            hn.trans_le ((min_le_left _ _).trans (min_le_right _ _))
          have h3 : 1 / ((n : ℝ) + 1) < t + u :=
            hn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have h4 : 1 / ((n : ℝ) + 1) < u - t :=
            hn.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          exact ⟨n, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rintro ⟨n, ⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩
          have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hΦc : Continuous Φ :=
        (continuous_const.add (continuous_const.mul
          (continuous_fst.comp contDiff_profOut.continuous))).prodMk
          (continuous_snd.comp contDiff_profOut.continuous)
      rw [hDom_eq, image_iUnion]
      exact MeasurableSet.iUnion fun n =>
        ((isCompact_Icc.prod isCompact_Icc).image hΦc).isClosed.measurableSet
    have hWm : Measurable W := by
      rw [funext hW_alt]
      refine Measurable.indicator ?_ hΦ_meas_img
      exact ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (measurable_const.sub ((hd3c.measurable.comp
          (((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_snd)).pow_const 2))))
    -- Fubini on `S_of Z` = `∫⁻ z, ∫⁻ q, W (√((q.1 - c)^2 + q.2^2), z)`!
    have hw_slice : ∀ q z, volume {w : ℝ | ((q, (z, w)) ∈ S_of Z)} =
        W (√((q.1 - c) ^ 2 + q.2 ^ 2), z) := by
      intro q z
      by_cases hqz : q ∈ Z ∧ d3 (q, z) < u
      · obtain ⟨_, st, hst, hΦeq, hd_eq⟩ := (hslice_eq q z).1 hqz
        rw [← hΦeq, hW_val st hst]
        set r2 := u ^ 2 - st.2 ^ 2
        have hr2 : 0 < r2 := by simp only [r2]; nlinarith [hst.2.1, hst.2.2]
        have hset : {w : ℝ | (q, (z, w)) ∈ S_of Z} = Ioo (-√r2) (√r2) := by
          ext w
          simp only [S_of, S, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true,
            hqz.1, hd_eq, sq_abs, mem_Ioo]
          constructor
          · intro hw
            have : |w| < √r2 := by rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg _) (by simp [r2]; linarith)
            exact abs_lt.1 this
          · intro hw
            have : w ^ 2 < r2 := by
              calc w ^ 2 = |w| ^ 2 := (sq_abs _).symm
                _ < (√r2) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg w, sqrt_nonneg r2]) (abs_lt.2 hw)
                _ = r2 := sq_sqrt hr2.le
            simp only [r2] at this; linarith
        rw [hset, Real.volume_Ioo, show √r2 - -√r2 = 2 * √r2 by ring]
      · have hemp : {w : ℝ | (q, (z, w)) ∈ S_of Z} = ∅ := by
          ext w; simp only [S_of, S, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ,
            and_true, mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩; apply hqz; refine ⟨h2, ?_⟩
          rw [← sqrt_sq (show 0 ≤ d3 (q, z) from infDist_nonneg), ← sqrt_sq hu0.le]
          exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_nonneg w])
        have hnot : ¬ ∃ st ∈ Dom, Φ st = (√((q.1 - c) ^ 2 + q.2 ^ 2), z) := by
          rintro ⟨st, hst, hΦeq⟩
          apply hqz; refine (hslice_eq q z).2 ⟨⟨st, hst, hΦeq⟩, st, hst, hΦeq, ?_⟩
          have hprof : (sign * (√((q.1 - c) ^ 2 + q.2 ^ 2) - R), z) = profOut st := by
            have h1 := congrArg Prod.fst hΦeq; have h2 := congrArg Prod.snd hΦeq
            simp only [Φ] at h1 h2
            ext
            · calc sign * (√((q.1 - c) ^ 2 + q.2 ^ 2) - R)
                  = sign ^ 2 * (profOut st).1 := by rw [← h1]; ring
                _ = _ := by rw [hsign2, one_mul]
            · exact h2.symm
          exact infDist_Sigma2_of_profOut (s := st.1) (t := st.2) hcase3
            (by rw [abs_lt]; exact ⟨by linarith [hst.1.1], by linarith [hst.1.2]⟩)
            (by rw [abs_lt]; exact ⟨by linarith [hst.2.1], by linarith [hst.2.2]⟩)
            (by simpa using hprof)
        rw [hemp, measure_empty, show W (√((q.1 - c) ^ 2 + q.2 ^ 2), z) = 0 from dif_neg hnot]
    -- Apply Fubini + shift `(q.1 - c, q.2)` + `lintegral_radial_r2` + 2D Jacobian on `Φ`!
    have hvol1 : volume (S_of Z) =
        ∫⁻ rz : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ univ, ENNReal.ofReal (2 * π * rz.1) * W rz := by
      rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), Measure.prod_apply (hSm_of hZo)]
      have h1 : ∀ q : ℝ × ℝ, volume (Prod.mk q ⁻¹' S_of Z) =
          ∫⁻ z : ℝ, W (√((q.1 - c) ^ 2 + q.2 ^ 2), z) := by
        intro q
        have hqm : MeasurableSet (Prod.mk q ⁻¹' S_of Z) :=
          (hSm_of hZo).preimage measurable_prodMk_left
        rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hqm]
        exact lintegral_congr fun z => hw_slice q z
      simp_rw [h1]
      have hunc : AEMeasurable
          (Function.uncurry fun (q : ℝ × ℝ) (z : ℝ) => W (√((q.1 - c) ^ 2 + q.2 ^ 2), z))
          (volume.prod volume) :=
        (hWm.comp ((Real.continuous_sqrt.measurable.comp
          ((((measurable_fst.comp measurable_fst).sub measurable_const).pow_const 2).add
            ((measurable_snd.comp measurable_fst).pow_const 2))).prodMk measurable_snd)).aemeasurable
      rw [lintegral_lintegral_swap hunc]
      have h2 : ∀ z : ℝ, ∫⁻ q : ℝ × ℝ, W (√((q.1 - c) ^ 2 + q.2 ^ 2), z) =
          ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (2 * π * ρ) * W (ρ, z) := by
        intro z
        have hmp := measurePreserving_sub_right (volume : Measure (ℝ × ℝ)) (c, (0 : ℝ))
        have hsh : ∫⁻ q : ℝ × ℝ, W (√((q.1 - c) ^ 2 + q.2 ^ 2), z) =
            ∫⁻ q : ℝ × ℝ, W (√(q.1 ^ 2 + q.2 ^ 2), z) := by
          have hgm : Measurable (fun q : ℝ × ℝ => W (√(q.1 ^ 2 + q.2 ^ 2), z)) :=
            hWm.comp ((Real.continuous_sqrt.measurable.comp
              ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))).prodMk
              measurable_const)
          simpa using hmp.lintegral_comp hgm
        rw [hsh]
        exact lintegral_radial_r2 (fun ρ => W (ρ, z))
          (hWm.comp (measurable_id.prodMk measurable_const))
      simp_rw [h2]
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
      symm
      exact lintegral_prod_symm
        (fun rz : ℝ × ℝ => ENNReal.ofReal (2 * π * rz.1) * W rz)
        ((ENNReal.measurable_ofReal.comp
          (measurable_const.mul measurable_fst)).mul hWm).aemeasurable
    -- Restrict to `Φ '' Dom ⊆ Ioi 0 ×ˢ univ` and apply `lintegral_image_eq_lintegral_abs_det_fderiv_mul`!
    have hsub_pos : Φ '' Dom ⊆ Ioi (0 : ℝ) ×ˢ univ := by
      rintro _ ⟨st, hst, rfl⟩; exact ⟨hΦ_pos st hst, trivial⟩
    have hsuppW : ∀ rz ∈ Ioi (0 : ℝ) ×ˢ univ,
        ENNReal.ofReal (2 * π * rz.1) * W rz =
          (Φ '' Dom).indicator (fun p => ENNReal.ofReal (2 * π * p.1) * W p) rz := by
      intro rz _
      by_cases hm : rz ∈ Φ '' Dom
      · exact (Set.indicator_of_mem hm (fun p => ENNReal.ofReal (2 * π * p.1) * W p)).symm
      · have hne : ¬ ∃ st ∈ Dom, Φ st = rz := fun ⟨st, h1, h2⟩ => hm ⟨st, h1, h2⟩
        rw [show W rz = 0 from dif_neg hne, mul_zero, Set.indicator_of_notMem hm]
    have hΦ_det : ∀ st ∈ Dom, HasFDerivAt Φ
          ((((sign • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp (profOutFDeriv st))) st ∧
        |((((sign • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp (profOutFDeriv st))).det| =
          1 + st.2 * deriv psi st.1 := by
      intro st hst
      let Slin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        (sign • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hfd : HasFDerivAt Φ (Slin.comp (profOutFDeriv st)) st := by
        have h1 : HasFDerivAt (fun p : ℝ × ℝ => (R + sign * p.1, p.2)) Slin (profOut st) :=
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul sign).const_add R).prodMk
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
            |>.congr_fderiv (by ext <;> simp [Slin])
        exact h1.comp st (hasFDerivAt_profOut st)
      refine ⟨hfd, ?_⟩
      change |LinearMap.det (Slin.toLinearMap.comp (profOutFDeriv st).toLinearMap)| = _
      rw [LinearMap.det_comp, abs_mul]
      have hdetS : |LinearMap.det Slin.toLinearMap| = 1 := by
        let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
          { toFun := fun q => ![q.1, q.2], invFun := fun v => (v 0, v 1)
            map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
            map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
            left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun v => by ext i; fin_cases i <;> rfl }
        let b := Module.Basis.ofEquivFun e
        rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
        have : LinearMap.toMatrix b b Slin.toLinearMap 0 0 = sign ∧
            LinearMap.toMatrix b b Slin.toLinearMap 0 1 = 0 ∧
            LinearMap.toMatrix b b Slin.toLinearMap 1 0 = 0 ∧
            LinearMap.toMatrix b b Slin.toLinearMap 1 1 = 1 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [LinearMap.toMatrix_apply, b, e, Slin]
        rw [this.1, this.2.1, this.2.2.1, this.2.2.2]; simp
        rcases sq_eq_one_iff.1 hsign2 with rfl | rfl <;> norm_num
      have hdetP := det_fderiv_profOut st
      rw [(hasFDerivAt_profOut st).fderiv] at hdetP
      change |LinearMap.det (profOutFDeriv st).toLinearMap| = _ at hdetP
      have hpos : 0 < 1 + st.2 * deriv psi st.1 :=
        one_add_t_deriv_psi_pos (by rw [abs_lt]; exact ⟨by linarith [hst.2.1], by linarith [hst.2.2]⟩)
      rw [hdetS, one_mul, hdetP, abs_of_pos hpos]
    rw [hvol1, setLIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) hsuppW,
      lintegral_indicator hΦ_meas_img, Measure.restrict_restrict hΦ_meas_img,
      inter_eq_self_of_subset_left hsub_pos,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        (measurableSet_Ioo.prod measurableSet_Ioo)
        (fun st hst => (hΦ_det st hst).1.hasFDerivWithinAt) hΦ_inj]
    -- Simplify integrand on `Dom = Ioo (-L0) L0 ×ˢ Ioo (-u) u` and integrate in `t` then `s`!
    let G : ℝ × ℝ → ℝ := fun st =>
      2 * π * (R + sign * (alphaP st.1 + st.2 * cos (psi st.1))) *
        (1 + st.2 * deriv psi st.1) * (2 * √(u ^ 2 - st.2 ^ 2))
    have hGc : Continuous G := by
      unfold G
      have hp1 : Continuous (fun st : ℝ × ℝ => psi st.1) :=
        contDiff_psi.continuous.comp continuous_fst
      have hdp1 : Continuous (fun st : ℝ × ℝ => deriv psi st.1) :=
        (contDiff_psi.continuous_deriv (by simp)).comp continuous_fst
      have ha1 : Continuous (fun st : ℝ × ℝ => alphaP st.1) :=
        contDiff_alphaP.continuous.comp continuous_fst
      exact ((continuous_const.mul (continuous_const.add (continuous_const.mul
        (ha1.add (continuous_snd.mul (continuous_cos.comp hp1)))))).mul
        (continuous_const.add (continuous_snd.mul hdp1))).mul
        (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.sub (continuous_snd.pow 2))))
    have hGnn : ∀ st ∈ Dom, 0 ≤ G st := fun st hst => by
      have h1 : 0 < R + sign * (alphaP st.1 + st.2 * cos (psi st.1)) := hΦ_pos st hst
      have h2 : 0 < 1 + st.2 * deriv psi st.1 :=
        one_add_t_deriv_psi_pos (by rw [abs_lt]; exact ⟨by linarith [hst.2.1], by linarith [hst.2.2]⟩)
      exact mul_nonneg (mul_nonneg (by positivity) h2.le) (by positivity)
    have hcg_dom : ∀ st ∈ Dom,
        ENNReal.ofReal |((((sign • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp (profOutFDeriv st))).det| •
          (ENNReal.ofReal (2 * π * (Φ st).1) * W (Φ st)) = ENNReal.ofReal (G st) := by
      intro st hst
      rw [(hΦ_det st hst).2, hW_val st hst, smul_eq_mul]
      have h1 : 0 ≤ 2 * π * (Φ st).1 := by have := hΦ_pos st hst; positivity
      have h2 : 0 ≤ 1 + st.2 * deriv psi st.1 := (one_add_t_deriv_psi_pos
        (by rw [abs_lt]; exact ⟨by linarith [hst.2.1], by linarith [hst.2.2]⟩)).le
      rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2]
      congr 1; simp only [G, Φ, profOut]; ring
    have hcg_dom' : ∀ st ∈ Dom,
        ENNReal.ofReal |(((sign • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp (profOutFDeriv st)).det| *
          (ENNReal.ofReal (2 * π * (Φ st).1) * W (Φ st)) = ENNReal.ofReal (G st) := hcg_dom
    rw [setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hcg_dom',
      ← ofReal_integral_eq_lintegral_ofReal (f := G)
        ((hGc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
        (ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) hGnn)]
    congr 1
    -- Fubini on `Ioo (-L0) L0 ×ˢ Ioo (-u) u`!
    have hGint : Integrable G
        ((volume.restrict (Ioo (-L0) L0)).prod (volume.restrict (Ioo (-u) u))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hGc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_prod G hGint]
    obtain ⟨hm0, hm1, hm2⟩ := semicircle_moments u hu0
    have hinner : ∀ s : ℝ, ∫ t in Ioo (-u) u, G (s, t) =
        2 * π * ((R + sign * alphaP s) * (π * u ^ 2) +
          sign * (deriv psi s * cos (psi s)) * (π / 4 * u ^ 4)) := by
      intro s
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -u ≤ u)]
      set c0 := 2 * π * (R + sign * alphaP s)
      set c1 := 2 * π * ((R + sign * alphaP s) * deriv psi s + sign * cos (psi s))
      set c2 := 2 * π * (sign * (deriv psi s * cos (psi s)))
      have hexp : (fun t : ℝ => G (s, t)) = fun t =>
          c0 * (2 * √(u ^ 2 - t ^ 2)) +
            (c1 * (t * (2 * √(u ^ 2 - t ^ 2))) + c2 * (t ^ 2 * (2 * √(u ^ 2 - t ^ 2)))) := by
        ext t; simp only [G, c0, c1, c2]; ring
      have hi0 : IntervalIntegrable (fun t => c0 * (2 * √(u ^ 2 - t ^ 2))) volume (-u) u :=
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      have hi1 : IntervalIntegrable (fun t => c1 * (t * (2 * √(u ^ 2 - t ^ 2)))) volume (-u) u :=
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      have hi2 : IntervalIntegrable (fun t => c2 * (t ^ 2 * (2 * √(u ^ 2 - t ^ 2)))) volume (-u) u :=
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      rw [hexp, intervalIntegral.integral_add hi0 (hi1.add hi2),
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul c0, intervalIntegral.integral_const_mul c1,
        intervalIntegral.integral_const_mul c2, hm0, hm1, hm2]
      simp only [c0, c2]; ring
    simp_rw [hinner]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [L0_pos] : -L0 ≤ L0)]
    have hca : Continuous (fun s => R + sign * alphaP s) :=
      continuous_const.add (continuous_const.mul contDiff_alphaP.continuous)
    have hcb : Continuous (fun s => deriv psi s * cos (psi s)) :=
      (contDiff_psi.continuous_deriv (by simp)).mul (continuous_cos.comp contDiff_psi.continuous)
    have hia : IntervalIntegrable (fun s => (2 * π * (π * u ^ 2)) * (R + sign * alphaP s))
        volume (-L0) L0 := (hca.const_mul _).intervalIntegrable _ _
    have hib : IntervalIntegrable
        (fun s => (2 * π * sign * (π / 4 * u ^ 4)) * (deriv psi s * cos (psi s)))
        volume (-L0) L0 := (hcb.const_mul _).intervalIntegrable _ _
    rw [show (fun s => 2 * π * ((R + sign * alphaP s) * (π * u ^ 2) +
          sign * (deriv psi s * cos (psi s)) * (π / 4 * u ^ 4))) =
        (fun s => (2 * π * (π * u ^ 2)) * (R + sign * alphaP s) +
          (2 * π * sign * (π / 4 * u ^ 4)) * (deriv psi s * cos (psi s))) from
          funext (fun s => by ring),
      intervalIntegral.integral_add hia hib,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_deriv_psi_mul_cos]
    ring
  -- Combine all 4 pieces!
  have hpos_out : 0 ≤ π * (2 * π * (∫ s in (-L0)..L0, (Rout + 1 * alphaP s))) * u ^ 2 +
      1 * π ^ 2 * u ^ 4 := by
    have : 0 ≤ ∫ s in (-L0)..L0, (Rout + 1 * alphaP s) :=
      intervalIntegral.integral_nonneg (by linarith [L0_pos]) fun s hs => by
        have : 0 ≤ alphaP s := by
          rcases eq_or_lt_of_le hs.1 with rfl | h1
          · simp [alphaP_of_le le_rfl]
          · rcases eq_or_lt_of_le hs.2 with rfl | h2
            · simp [alphaP_of_ge le_rfl]
            · exact (alphaP_pos ⟨h1, h2⟩).le
        unfold Rout; linarith
    positivity
  have hpos_hole : 0 ≤ π * (2 * π * (∫ s in (-L0)..L0, (Rin + -1 * alphaP s))) * u ^ 2 +
      -1 * π ^ 2 * u ^ 4 := by
    have hint_ge : 20 * L0 ≤ ∫ s in (-L0)..L0, (Rin + -1 * alphaP s) := by
      have hc : Continuous (fun s => Rin + -1 * alphaP s) :=
        continuous_const.add (continuous_const.mul contDiff_alphaP.continuous)
      calc 20 * L0 = ∫ _ in (-L0)..L0, (10 : ℝ) := by simp; ring
        _ ≤ ∫ s in (-L0)..L0, (Rin + -1 * alphaP s) :=
          intervalIntegral.integral_mono_on (by linarith [L0_pos]) intervalIntegrable_const
            (hc.intervalIntegrable _ _) fun s hs => by unfold Rin; linarith [alphaP_le_L0 hs]
    have hI : 9 ≤ 2 * ∫ s in (-L0)..L0, (Rin + -1 * alphaP s) := by linarith [L0_ge]
    have hu2_le : u ^ 2 ≤ 9 := by nlinarith
    have h3 : u ^ 4 ≤ 9 * u ^ 2 := by
      calc u ^ 4 = u ^ 2 * u ^ 2 := by ring
        _ ≤ 9 * u ^ 2 := mul_le_mul_of_nonneg_right hu2_le (sq_nonneg u)
    have h4 : u ^ 4 ≤ (2 * ∫ s in (-L0)..L0, (Rin + -1 * alphaP s)) * u ^ 2 :=
      h3.trans (mul_le_mul_of_nonneg_right hI (sq_nonneg u))
    have h5 : π ^ 2 * u ^ 4 ≤ π ^ 2 * ((2 * ∫ s in (-L0)..L0, (Rin + -1 * alphaP s)) * u ^ 2) :=
      mul_le_mul_of_nonneg_left h4 (sq_nonneg π)
    linarith
  have hpos_plate : 0 ≤ π * (2 * volume.real plateDo) * u ^ 2 := by
    have := measureReal_nonneg (μ := volume) (s := plateDo); positivity
  rw [hvol_split, hvol_plate,
    hvol_rim 0 Rout 1 Zout (Or.inl ⟨rfl, rfl, rfl, rfl⟩),
    hvol_rim Chole Rin (-1) (Zh Chole) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)),
    hvol_rim (-Chole) Rin (-1) (Zh (-Chole)) (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)),
    ← ENNReal.ofReal_add hpos_plate hpos_out,
    ← ENNReal.ofReal_add (add_nonneg hpos_plate hpos_out) hpos_hole,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hpos_plate hpos_out) hpos_hole) hpos_hole]
  congr 1
  simp only [areaSigma2, one_mul, neg_one_mul, ← sub_eq_add_neg]
  ring

lemma tubeVolume_M1 (r : ℝ) (hr : r ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    tubeVolume M1 r =
      (π * areaSigma2 * (1 + r) ^ 2 - π ^ 2 * (1 + r) ^ 4) -
        if r < 1 then (π * areaSigma2 * (1 - r) ^ 2 - π ^ 2 * (1 - r) ^ 4) else 0 := by
  have hr1 : 1 / 2 < r := hr.1
  have hr2 : r < 3 / 2 := hr.2
  have ha_mem : 1 + r ∈ Ioo (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
  have hA : 2000 * π < areaSigma2 := areaSigma2_gt
  have hval_nn : ∀ u ∈ Ioo (0 : ℝ) 3, 0 ≤ π * areaSigma2 * u ^ 2 - π ^ 2 * u ^ 4 := by
    intro u ⟨hu1, hu2⟩
    have hu2_le : u ^ 2 ≤ 9 := by nlinarith
    have h1 : u ^ 4 ≤ 9 * u ^ 2 := by
      calc u ^ 4 = u ^ 2 * u ^ 2 := by ring
        _ ≤ 9 * u ^ 2 := mul_le_mul_of_nonneg_right hu2_le (sq_nonneg u)
    have h2 : 9 * π ≤ areaSigma2 := by linarith [pi_pos]
    have h3 : π * u ^ 4 ≤ areaSigma2 * u ^ 2 := by
      calc π * u ^ 4 ≤ π * (9 * u ^ 2) := mul_le_mul_of_nonneg_left h1 pi_pos.le
        _ = (9 * π) * u ^ 2 := by ring
        _ ≤ areaSigma2 * u ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg u)
    have h4 := mul_le_mul_of_nonneg_left h3 pi_pos.le
    linarith
  by_cases hle1 : r ≤ 1
  · set c := 1 - r
    have hc0 : 0 ≤ c := sub_nonneg.2 hle1
    have hc_nn : 0 ≤ π * areaSigma2 * c ^ 2 - π ^ 2 * c ^ 4 := by
      rcases eq_or_lt_of_le hc0 with hc_z | hc_p
      · simp [← hc_z]
      · exact hval_nn c ⟨hc_p, by simp [c]; linarith⟩
    have hif_eq : (if r < 1 then π * areaSigma2 * c ^ 2 - π ^ 2 * c ^ 4 else 0) =
        π * areaSigma2 * c ^ 2 - π ^ 2 * c ^ 4 := by
      rcases lt_or_eq_of_le hle1 with hlt | rfl
      · exact if_pos hlt
      · simp [c]
    rw [hif_eq]
    let Sc : Set (Euclidean 4) := {x | infDist (equiv31.symm x).1 Sigma2 ^ 2 + x 3 ^ 2 ≤ c ^ 2}
    have hdiff : tubeNeighborhood M1 r = tube4Sigma2 (1 + r) \ Sc := by
      ext x
      simp only [tubeNeighborhood, tube4Sigma2, Sc, mem_ofPred_eq, Set.mem_sdiff, not_le,
        infDist_M1_lt_iff hr]
      set V := infDist (equiv31.symm x).1 Sigma2 ^ 2 + x 3 ^ 2
      have hV : 0 ≤ V := by positivity
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · calc V = (√V) ^ 2 := (sq_sqrt hV).symm
            _ < (1 + r) ^ 2 := sq_lt_sq' (by linarith [sqrt_nonneg V]) h2
        · calc c ^ 2 < (√V) ^ 2 := sq_lt_sq' (by linarith [sqrt_nonneg V]) h1
            _ = V := sq_sqrt hV
      · rintro ⟨h2, h1⟩
        refine ⟨?_, ?_⟩
        · have : √(c ^ 2) < √V := sqrt_lt_sqrt (sq_nonneg _) h1
          rwa [sqrt_sq hc0] at this
        · have : √V < √((1 + r) ^ 2) := sqrt_lt_sqrt hV h2
          rwa [sqrt_sq ha_mem.1.le] at this
    have hSc_vol : volume Sc = ENNReal.ofReal (π * areaSigma2 * c ^ 2 - π ^ 2 * c ^ 4) := by
      let T : ℕ → Set (Euclidean 4) := fun n => tube4Sigma2 (c + 1 / ((n : ℝ) + 2))
      have hanti : Antitone T := fun m n hmn x (hx : _ < _) =>
        lt_of_lt_of_le hx (pow_le_pow_left₀ (by positivity)
          (add_le_add_right (div_le_div_of_nonneg_left zero_le_one (by positivity)
            (add_le_add_left (Nat.cast_le.2 hmn) 2)) c) 2)
      have hTm : ∀ n, NullMeasurableSet (T n) volume := fun n =>
        (isOpen_lt ((((continuous_infDist_pt Sigma2).comp proj3_contDiff.continuous).pow 2).add
          ((PiLp.continuous_apply 2 _ 3).pow 2)) continuous_const).nullMeasurableSet
      have hTv : ∀ n, volume (T n) = ENNReal.ofReal
          (π * areaSigma2 * (c + 1 / ((n : ℝ) + 2)) ^ 2 -
            π ^ 2 * (c + 1 / ((n : ℝ) + 2)) ^ 4) := by
        intro n
        have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact volume_tube4Sigma2 _ ⟨by positivity, by simp [c] at *; linarith⟩
      have ht_lim : Tendsto (fun n : ℕ => c + 1 / ((n : ℝ) + 2)) atTop (𝓝 c) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        simpa using (tendsto_const_nhds (x := c)).add h0
      have hiI : (⋂ n, T n) = Sc := by
        ext x; simp only [mem_iInter, T, tube4Sigma2, Sc, mem_ofPred_eq]
        refine ⟨fun hall => le_of_tendsto_of_tendsto tendsto_const_nhds (ht_lim.pow 2)
            (Filter.Eventually.of_forall fun n => (hall n).le), fun hle n => ?_⟩
        have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
        exact lt_of_le_of_lt hle (sq_lt_sq' (by linarith) (by linarith))
      have ht1 : Tendsto (fun n => volume (T n)) atTop (𝓝 (volume Sc)) := by
        rw [← hiI]; exact tendsto_measure_iInter_atTop hTm hanti
          ⟨0, by rw [hTv 0]; exact ENNReal.ofReal_ne_top⟩
      have ht2 : Tendsto (fun n => volume (T n)) atTop
          (𝓝 (ENNReal.ofReal (π * areaSigma2 * c ^ 2 - π ^ 2 * c ^ 4))) := by
        simp_rw [hTv]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_const_nhds.mul (ht_lim.pow 2)).sub (tendsto_const_nhds.mul (ht_lim.pow 4)))
      exact tendsto_nhds_unique ht1 ht2
    have hsub : Sc ⊆ tube4Sigma2 (1 + r) := fun x (hx : _ ≤ c ^ 2) =>
      lt_of_le_of_lt hx (sq_lt_sq' (by simp [c]; linarith) (by simp [c]; linarith))
    have hScm : NullMeasurableSet Sc volume :=
      (isClosed_le ((((continuous_infDist_pt Sigma2).comp proj3_contDiff.continuous).pow 2).add
        ((PiLp.continuous_apply 2 _ 3).pow 2)) continuous_const).nullMeasurableSet
    have hsub_nn : 0 ≤ (π * areaSigma2 * (1 + r) ^ 2 - π ^ 2 * (1 + r) ^ 4) -
        (π * areaSigma2 * c ^ 2 - π ^ 2 * c ^ 4) := by
      have hvol_le : volume Sc ≤ volume (tube4Sigma2 (1 + r)) := measure_mono hsub
      rw [hSc_vol, volume_tube4Sigma2 (1 + r) ha_mem,
        ENNReal.ofReal_le_ofReal_iff (hval_nn (1 + r) ha_mem)] at hvol_le
      exact sub_nonneg.2 hvol_le
    rw [tubeVolume, Measure.real, hdiff,
      measure_sdiff hsub hScm (by rw [hSc_vol]; exact ENNReal.ofReal_ne_top),
      volume_tube4Sigma2 (1 + r) ha_mem, hSc_vol,
      ← ENNReal.ofReal_sub _ hc_nn, ENNReal.toReal_ofReal hsub_nn]
  · have hgt : 1 < r := not_le.1 hle1
    rw [if_neg (by linarith), sub_zero]
    have heq : tubeNeighborhood M1 r = tube4Sigma2 (1 + r) := by
      ext x
      simp only [tubeNeighborhood, tube4Sigma2, mem_ofPred_eq, infDist_M1_lt_iff hr]
      set V := infDist (equiv31.symm x).1 Sigma2 ^ 2 + x 3 ^ 2
      have hV : 0 ≤ V := by positivity
      refine ⟨fun ⟨_, h2⟩ => by
          calc V = (√V) ^ 2 := (sq_sqrt hV).symm
            _ < (1 + r) ^ 2 := sq_lt_sq' (by linarith [sqrt_nonneg V]) h2,
        fun h2 => ⟨by linarith [sqrt_nonneg V], ?_⟩⟩
      have : √V < √((1 + r) ^ 2) := sqrt_lt_sqrt hV h2
      rwa [sqrt_sq ha_mem.1.le] at this
    rw [tubeVolume, Measure.real, heq, volume_tube4Sigma2 (1 + r) ha_mem,
      ENNReal.toReal_ofReal (hval_nn (1 + r) ha_mem)]

/-! ### Section 6: Connected-component count under homotopy equivalence and final assembly -/

lemma isConnected_tubeNeighborhood {S : Set (Euclidean 4)} (hS : IsConnected S)
    {r : ℝ} (hr : 0 < r) : IsConnected (tubeNeighborhood S r) := by
  have heq : tubeNeighborhood S r = ⋃ p ∈ S, Metric.ball p r := by
    ext x; simp [tubeNeighborhood, infDist_lt_iff hS.nonempty]
  obtain ⟨p0, hp0⟩ := hS.nonempty
  refine ⟨⟨p0, by rw [heq]; exact mem_biUnion hp0 (mem_ball_self hr)⟩, ?_⟩
  have hsub : S ⊆ tubeNeighborhood S r := fun p hp => by
    rw [heq]; exact mem_biUnion hp (mem_ball_self hr)
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  rw [heq] at ha hb
  obtain ⟨pa, hpa, hda⟩ := mem_iUnion₂.1 ha
  obtain ⟨pb, hpb, hdb⟩ := mem_iUnion₂.1 hb
  have hba : Metric.ball pa r ⊆ tubeNeighborhood S r := fun x hx => by
    rw [heq]; exact mem_biUnion hpa hx
  have hbb : Metric.ball pb r ⊆ tubeNeighborhood S r := fun x hx => by
    rw [heq]; exact mem_biUnion hpb hx
  refine ⟨(S ∪ Metric.ball pa r) ∪ Metric.ball pb r,
    union_subset (union_subset hsub hba) hbb, Or.inl (Or.inr hda), Or.inr hdb, ?_⟩
  exact (hS.isPreconnected.union' ⟨pa, hpa, mem_ball_self hr⟩
    (convex_ball pa r).isPreconnected).union'
    ⟨pb, Or.inl hpb, mem_ball_self hr⟩ (convex_ball pb r).isPreconnected

lemma preconnected_discrete_const {Z α : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    [TopologicalSpace α] [DiscreteTopology α] {f : Z → α} (hf : Continuous f) (z₁ z₂ : Z) :
    f z₁ = f z₂ := by
  have hcl : IsClopen (f ⁻¹' {f z₁}) :=
    ⟨(isClosed_discrete _).preimage hf, (isOpen_discrete _).preimage hf⟩
  have huniv : f ⁻¹' {f z₁} = univ :=
    (isClopen_iff.1 hcl).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨z₁, rfl⟩)
  exact (mem_singleton_iff.1 (huniv ▸ trivial : z₂ ∈ f ⁻¹' {f z₁})).symm

lemma not_isHomotopyEquivalence_of_components {E : Type*} [TopologicalSpace E]
    {X Y : Set E} {k m : ℕ} (hkm : m < k)
    (U : Fin k → Set E) (hUopen : ∀ a, IsOpen (U a)) (hUconn : ∀ a, IsConnected (U a))
    (hUdisj : Pairwise (fun a b => Disjoint (U a) (U b))) (hX : X = ⋃ a, U a)
    (V : Fin m → Set E) (hVconn : ∀ b, IsConnected (V b)) (hY : Y = ⋃ b, V b)
    (hsub : X ⊆ Y) :
    ¬ IsHomotopyEquivalence ⟨Set.inclusion hsub, continuous_inclusion hsub⟩ := by
  rintro ⟨g, ⟨H⟩, _⟩
  have hUsub : ∀ a, U a ⊆ X := fun a x hx => hX ▸ mem_iUnion.2 ⟨a, hx⟩
  have hexU : ∀ x : ↥X, ∃ a, x.1 ∈ U a := fun x => mem_iUnion.1 (hX ▸ x.2)
  let idx : ↥X → Fin k := fun x => Classical.choose (hexU x)
  have hidx_mem : ∀ x : ↥X, x.1 ∈ U (idx x) := fun x => Classical.choose_spec (hexU x)
  have hidx_eq : ∀ (x : ↥X) (a : Fin k), x.1 ∈ U a → idx x = a := fun x a hxa => by
    by_contra hne; exact Set.disjoint_left.1 (hUdisj hne) (hidx_mem x) hxa
  have hidx_cont : Continuous idx := continuous_discrete_rng.2 fun a => by
    have hpre : idx ⁻¹' {a} = Subtype.val ⁻¹' U a := by
      ext x; exact ⟨fun h => h ▸ hidx_mem x, hidx_eq x a⟩
    rw [hpre]; exact (hUopen a).preimage continuous_subtype_val
  let pick : Fin k → ↥X := fun a =>
    ⟨(hUconn a).nonempty.some, hUsub a (hUconn a).nonempty.some_mem⟩
  have hret : ∀ a : Fin k, idx (g ⟨(pick a).1, hsub (pick a).2⟩) = a := fun a => by
    let γ : unitInterval → Fin k := fun t => idx (H (t, pick a))
    have hγ : Continuous γ :=
      hidx_cont.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    have heq : γ 0 = γ 1 := preconnected_discrete_const hγ 0 1
    have h0 : γ 0 = idx (g ⟨(pick a).1, hsub (pick a).2⟩) := by simp [γ]
    have h1 : γ 1 = a := by
      simpa [γ] using hidx_eq (pick a) a (hUconn a).nonempty.some_mem
    exact h0.symm.trans (heq.trans h1)
  have hexV : ∀ a : Fin k, ∃ b : Fin m, (pick a).1 ∈ V b :=
    fun a => mem_iUnion.1 (hY ▸ hsub (pick a).2)
  let φ : Fin k → Fin m := fun a => Classical.choose (hexV a)
  have hφ : ∀ a : Fin k, (pick a).1 ∈ V (φ a) := fun a => Classical.choose_spec (hexV a)
  have hni : ¬ Function.Injective φ := fun hi =>
    not_le.2 hkm (by simpa using Fintype.card_le_of_injective φ hi)
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨a₁, a₂, hφeq, hne⟩ := hni
  set b := φ a₂
  have hVsub : V b ⊆ Y := fun y hy => hY ▸ mem_iUnion.2 ⟨b, hy⟩
  let ψ : ↥(V b) → Fin k := fun y => idx (g ⟨y.1, hVsub y.2⟩)
  have hψ : Continuous ψ :=
    hidx_cont.comp (g.continuous.comp (continuous_subtype_val.subtype_mk (fun y => hVsub y.2)))
  have _ : PreconnectedSpace ↥(V b) := Subtype.preconnectedSpace (hVconn b).isPreconnected
  have hcst : ψ ⟨(pick a₁).1, hφeq ▸ hφ a₁⟩ = ψ ⟨(pick a₂).1, hφ a₂⟩ :=
    preconnected_discrete_const hψ _ _
  exact hne ((hret a₁).symm.trans (hcst.trans (hret a₂)))

lemma tubeNeighborhood_translate (S : Set (Euclidean 4)) (v : Euclidean 4) (r : ℝ) :
    tubeNeighborhood ((fun x => x + v) '' S) r = (fun x => x + v) '' tubeNeighborhood S r := by
  ext x
  simp only [tubeNeighborhood, mem_ofPred_eq, mem_image]
  have hinf : infDist x ((fun y => y + v) '' S) = infDist (x - v) S := by
    rw [← infDist_image (IsometryEquiv.addRight (-v)).isometry]
    have h1 : IsometryEquiv.addRight (-v) x = x - v := (sub_eq_add_neg x v).symm
    have h2 : (IsometryEquiv.addRight (-v)) '' ((fun y => y + v) '' S) = S := by
      ext z; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; change w + v + -v ∈ S; simpa using hw
      · intro hz; refine ⟨z + v, ⟨z, hz, rfl⟩, ?_⟩; change z + v + -v = z; simp
    rw [h1, h2]
  rw [hinf]
  exact ⟨fun h => ⟨x - v, h, sub_add_cancel x v⟩,
    by rintro ⟨y, hy, rfl⟩; rwa [add_sub_cancel_right]⟩

lemma tubeVolume_translate (S : Set (Euclidean 4)) (v : Euclidean 4) (r : ℝ) :
    tubeVolume ((fun x => x + v) '' S) r = tubeVolume S r := by
  have hm : MeasurableSet (tubeNeighborhood S r) :=
    (isOpen_lt (continuous_infDist_pt S) continuous_const).measurableSet
  have heq : (fun x : Euclidean 4 => x + v) '' tubeNeighborhood S r =
      (fun x : Euclidean 4 => x - v) ⁻¹' tubeNeighborhood S r := by
    ext x; simp [sub_eq_add_neg]
  rw [tubeVolume, tubeVolume, Measure.real, Measure.real, tubeNeighborhood_translate, heq,
    (measurePreserving_sub_right volume v).measure_preimage hm.nullMeasurableSet]

/-- Complete construction of the counterexample `M ⊂ ℝ⁴` disproving Conjecture 1 of MO 448377. -/
theorem exists_counterexample :
    ∃ M : Set (Euclidean 4),
      IsEmbeddedClosedManifold 3 M ∧
      (1 : ℝ) ∈ topologyChangeSet M ∧
      ContDiffAt ℝ ∞ (tubeVolume M) 1 := by
  set A1 := areaSigma2
  have hA1 : 2000 * π < A1 := areaSigma2_gt
  set R2 : ℝ := A1 / (12 * π)
  have hR2 : 100 < R2 := by
    have : 12 * π * 100 < A1 := by linarith [pi_pos]
    exact (lt_div_iff₀ (by positivity)).2 (by linarith)
  set R3 : ℝ := 2 * R2
  have hR3 : 200 < R3 := by linarith
  -- Bound radius `B1` for `M1`
  obtain ⟨B1, hB1_sub⟩ := isCompact_M1.isBounded.subset_ball (0 : Euclidean 4)
  set B : ℝ := max (max B1 1) (2 * R3 + 20)
  have hB_pos : 20 < B := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let sh : ℝ → Euclidean 4 := fun t => EuclideanSpace.single 0 t
  let K : Fin 4 → Set (Euclidean 4)
    | 0 => M1
    | 1 => (fun x => x + sh (3 * B)) '' M2 R2
    | 2 => (fun x => x + sh (6 * B)) '' M3 R3
    | 3 => (fun x => x + sh (9 * B)) '' M3 R3
  have hK_comp : ∀ i, IsCompact (K i) := fun i => by
    fin_cases i
    · exact isCompact_M1
    · exact (isCompact_M2 R2 (by linarith)).image (continuous_id.add continuous_const)
    · exact (isCompact_M3 R3 (by linarith)).image (continuous_id.add continuous_const)
    · exact (isCompact_M3 R3 (by linarith)).image (continuous_id.add continuous_const)
  have hK_ne : ∀ i, (K i).Nonempty := fun i => by
    fin_cases i
    · exact isConnected_M1.nonempty
    · exact ((isConnected_M2Single (-3) R2 (by linarith)).nonempty.mono subset_union_left).image _
    · exact (isConnected_M3 R3 (by linarith)).nonempty.image _
    · exact (isConnected_M3 R3 (by linarith)).nonempty.image _
  have hK_ball : ∀ i : Fin 4, K i ⊆ Metric.ball (sh (3 * B * (i : ℕ))) B := by
    intro i; fin_cases i
    · show M1 ⊆ ball (sh (3 * B * ((0 : Fin 4) : ℕ))) B
      have h0 : sh (3 * B * ((0 : Fin 4) : ℕ)) = 0 := by simp [sh]
      rw [h0]
      exact hB1_sub.trans (ball_subset_ball (le_trans (le_max_left _ _) (le_max_left _ _)))
    · rintro _ ⟨x, hx, rfl⟩
      have hxb : ‖x‖ < B := lt_of_lt_of_le (mem_ball_zero_iff.1 (M2_subset_ball R2 (by linarith) hx))
        (le_trans (by linarith : R2 + 10 ≤ 2 * R3 + 20) (le_max_right _ _))
      simpa [sh, dist_eq_norm] using hxb
    · rintro _ ⟨x, hx, rfl⟩
      have hxb : ‖x‖ < B := lt_of_lt_of_le (mem_ball_zero_iff.1 (M3_subset_ball R3 (by linarith) hx))
        (le_trans (by linarith : 2 * R3 ≤ 2 * R3 + 20) (le_max_right _ _))
      rw [mem_ball, dist_eq_norm, show (3 : ℝ) * B * (2 : ℕ) = 6 * B by push_cast; ring,
        add_sub_cancel_right]; exact hxb
    · rintro _ ⟨x, hx, rfl⟩
      have hxb : ‖x‖ < B := lt_of_lt_of_le (mem_ball_zero_iff.1 (M3_subset_ball R3 (by linarith) hx))
        (le_trans (by linarith : 2 * R3 ≤ 2 * R3 + 20) (le_max_right _ _))
      rw [mem_ball, dist_eq_norm, show (3 : ℝ) * B * (3 : ℕ) = 9 * B by push_cast; ring,
        add_sub_cancel_right]; exact hxb
  have hK_tube_ball : ∀ (i : Fin 4) {r : ℝ}, 0 < r → r < 2 →
      tubeNeighborhood (K i) r ⊆ Metric.ball (sh (3 * B * (i : ℕ))) (B + 2) := by
    intro i r _ hr2 x hx
    obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff (hK_ne i)).1 hx
    have hyb := mem_ball.1 (hK_ball i hy)
    rw [mem_ball]; linarith [dist_triangle x y (sh (3 * B * (i : ℕ)))]
  have hballs_disj : Pairwise (fun i j : Fin 4 =>
      Disjoint (Metric.ball (sh (3 * B * (i : ℕ))) (B + 2))
        (Metric.ball (sh (3 * B * (j : ℕ))) (B + 2))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm, show sh (3 * B * (i : ℕ)) - sh (3 * B * (j : ℕ)) =
      EuclideanSpace.single 0 (3 * B * ((i : ℝ) - (j : ℝ))) by
      ext m; simp [sh]; split_ifs <;> ring,
      PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 3 * B)]
    have hij1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith
  have hK_disj : Pairwise (fun i j : Fin 4 => Disjoint (K i) (K j)) := fun i j hij =>
    (hballs_disj hij).mono ((hK_ball i).trans (ball_subset_ball (by linarith)))
      ((hK_ball j).trans (ball_subset_ball (by linarith)))
  have hK_reg : ∀ i, IsLocalRegularZeroSet (K i) := fun i => by
    fin_cases i
    · exact isLocalRegularZeroSet_M1
    · exact isLocalRegularZeroSet_translate _ (isLocalRegularZeroSet_M2 R2 (by linarith))
    · exact isLocalRegularZeroSet_translate _ (isLocalRegularZeroSet_M3 R3 (by linarith))
    · exact isLocalRegularZeroSet_translate _ (isLocalRegularZeroSet_M3 R3 (by linarith))
  let M : Set (Euclidean 4) := ((K 0 ∪ K 1) ∪ K 2) ∪ K 3
  have hM_eq : M = ⋃ i : Fin 4, K i := by
    ext x; simp only [M, mem_union, mem_iUnion]
    exact ⟨fun h => by
        rcases h with ((h | h) | h) | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩,
      fun ⟨i, h⟩ => by
        fin_cases i
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h⟩
  have hM_comp : IsCompact M :=
    (((hK_comp 0).union (hK_comp 1)).union (hK_comp 2)).union (hK_comp 3)
  have hM_ne : M.Nonempty := (hK_ne 0).mono (subset_union_left.trans (subset_union_left.trans subset_union_left))
  have hM_reg : IsLocalRegularZeroSet M := by
    have h01 := isLocalRegularZeroSet_union (hK_comp 0).isClosed (hK_comp 1).isClosed
      (@hK_disj 0 1 (by simp)) (hK_reg 0) (hK_reg 1)
    have h012 := isLocalRegularZeroSet_union ((hK_comp 0).union (hK_comp 1)).isClosed
      (hK_comp 2).isClosed (Disjoint.union_left (@hK_disj 0 2 (by simp)) (@hK_disj 1 2 (by simp)))
      h01 (hK_reg 2)
    exact isLocalRegularZeroSet_union (((hK_comp 0).union (hK_comp 1)).union (hK_comp 2)).isClosed
      (hK_comp 3).isClosed
      (Disjoint.union_left (Disjoint.union_left (@hK_disj 0 3 (by simp)) (@hK_disj 1 3 (by simp)))
        (@hK_disj 2 3 (by simp))) h012 (hK_reg 3)
  have htube_union : ∀ r : ℝ, tubeNeighborhood M r = ⋃ i : Fin 4, tubeNeighborhood (K i) r := by
    intro r; ext x
    simp only [tubeNeighborhood, mem_ofPred_eq, mem_iUnion, infDist_lt_iff hM_ne]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rw [hM_eq] at hy; obtain ⟨i, hyi⟩ := mem_iUnion.1 hy
      exact ⟨i, (infDist_lt_iff (hK_ne i)).2 ⟨y, hyi, hxy⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨y, hyi, hxy⟩ := (infDist_lt_iff (hK_ne i)).1 hi
      exact ⟨y, by rw [hM_eq]; exact mem_iUnion.2 ⟨i, hyi⟩, hxy⟩
  refine ⟨M, isEmbeddedClosedManifold_of_localRegularZeroSet hM_comp hM_ne hM_reg, ?_, ?_⟩
  · -- `1 ∈ topologyChangeSet M`: for every `δ > 0`, pick `ε = min (δ / 2) (1 / 4) ∈ (0, 1/2)`;
    -- `M_1` has 5 connected components while `M_{1 + ε}` has 4 connected components!
    intro δ hδ
    set ε := min (δ / 2) (1 / 4)
    have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
    have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε4 : ε ≤ 1 / 4 := min_le_right _ _
    have hsub : tubeNeighborhood M 1 ⊆ tubeNeighborhood M (1 + ε) :=
      fun x (hx : infDist x M < 1) => by change infDist x M < 1 + ε; linarith
    refine ⟨ε, hε0, hεδ, hsub, ?_⟩
    have hM2_split : ∀ r : ℝ, tubeNeighborhood (K 1) r =
        ((fun x => x + sh (3 * B)) '' tubeNeighborhood (M2Single (-3) R2) r) ∪
        ((fun x => x + sh (3 * B)) '' tubeNeighborhood (M2Single 3 R2) r) := by
      intro r
      rw [show K 1 = (fun x => x + sh (3 * B)) '' M2 R2 from rfl,
        tubeNeighborhood_translate, ← image_union]
      congr 1; ext x
      simp only [tubeNeighborhood, M2, mem_ofPred_eq, mem_union,
        infDist_lt_iff ((isConnected_M2Single (-3) R2 (by linarith)).nonempty.mono subset_union_left),
        infDist_lt_iff (isConnected_M2Single (-3) R2 (by linarith)).nonempty,
        infDist_lt_iff (isConnected_M2Single 3 R2 (by linarith)).nonempty]
      exact ⟨fun ⟨y, hy, hd⟩ => hy.elim (fun h => Or.inl ⟨y, h, hd⟩) (fun h => Or.inr ⟨y, h, hd⟩),
        fun h => h.elim (fun ⟨y, hy, hd⟩ => ⟨y, Or.inl hy, hd⟩) (fun ⟨y, hy, hd⟩ => ⟨y, Or.inr hy, hd⟩)⟩
    have hopen_t : ∀ S : Set (Euclidean 4), ∀ r, IsOpen (tubeNeighborhood S r) :=
      fun S r => isOpen_lt (continuous_infDist_pt S) continuous_const
    have hopen_sh : ∀ (S : Set (Euclidean 4)) (v : Euclidean 4) (r : ℝ),
        IsOpen ((fun x => x + v) '' tubeNeighborhood S r) := fun S v r => by
      rw [← tubeNeighborhood_translate]; exact hopen_t _ r
    -- 5 components at `r = 1`:
    let U5 : Fin 5 → Set (Euclidean 4)
      | 0 => tubeNeighborhood (K 0) 1
      | 1 => (fun x => x + sh (3 * B)) '' tubeNeighborhood (M2Single (-3) R2) 1
      | 2 => (fun x => x + sh (3 * B)) '' tubeNeighborhood (M2Single 3 R2) 1
      | 3 => tubeNeighborhood (K 2) 1
      | 4 => tubeNeighborhood (K 3) 1
    have hU5_disj12 : Disjoint (U5 1) (U5 2) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx1, rfl⟩ ⟨y, hx2, heq⟩
      have hxy : y = x := add_right_cancel heq
      subst y
      change infDist x (M2Single (-3) R2) < 1 at hx1
      change infDist x (M2Single 3 R2) < 1 at hx2
      rw [infDist_M2Single (-3) R2 (by linarith)] at hx1
      rw [infDist_M2Single 3 R2 (by linarith)] at hx2
      have h1 : √((x 0 - -3) ^ 2 + (√(x 1 ^ 2 + x 2 ^ 2) - R2) ^ 2 + x 3 ^ 2) < 3 := by
        linarith [(abs_lt.1 hx1).2]
      have h2 : √((x 0 - 3) ^ 2 + (√(x 1 ^ 2 + x 2 ^ 2) - R2) ^ 2 + x 3 ^ 2) < 3 := by
        linarith [(abs_lt.1 hx2).2]
      have hs1 : (x 0 + 3) ^ 2 < 9 := by
        have := (sq_lt_sq' (by linarith [sqrt_nonneg ((x 0 - -3) ^ 2 + (√(x 1 ^ 2 + x 2 ^ 2) - R2) ^ 2 + x 3 ^ 2)]) h1)
        rw [sq_sqrt (by positivity)] at this
        nlinarith [sq_nonneg (√(x 1 ^ 2 + x 2 ^ 2) - R2), sq_nonneg (x 3)]
      have hs2 : (x 0 - 3) ^ 2 < 9 := by
        have := (sq_lt_sq' (by linarith [sqrt_nonneg ((x 0 - 3) ^ 2 + (√(x 1 ^ 2 + x 2 ^ 2) - R2) ^ 2 + x 3 ^ 2)]) h2)
        rw [sq_sqrt (by positivity)] at this
        nlinarith [sq_nonneg (√(x 1 ^ 2 + x 2 ^ 2) - R2), sq_nonneg (x 3)]
      have hx0_neg : x 0 < 0 := by nlinarith
      have hx0_pos : 0 < x 0 := by nlinarith
      linarith
    have hU5_in : ∀ a : Fin 5, ∃ i : Fin 4,
        (a = 0 ∧ i = 0 ∨ (a = 1 ∨ a = 2) ∧ i = 1 ∨ a = 3 ∧ i = 2 ∨ a = 4 ∧ i = 3) ∧
        U5 a ⊆ tubeNeighborhood (K i) 1 := by
      intro a; fin_cases a
      · exact ⟨0, Or.inl ⟨rfl, rfl⟩, Subset.rfl⟩
      · exact ⟨1, Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩), by rw [hM2_split 1]; exact subset_union_left⟩
      · exact ⟨1, Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩), by rw [hM2_split 1]; exact subset_union_right⟩
      · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Subset.rfl⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Subset.rfl⟩
    have hr' : 0 < 1 + ε := by linarith
    have hK1_conn : IsConnected (tubeNeighborhood (K 1) (1 + ε)) := by
      rw [hM2_split (1 + ε)]
      have hcL := (isConnected_tubeNeighborhood
        (isConnected_M2Single (-3) R2 (by linarith)) hr').image
        (fun x => x + sh (3 * B)) (continuous_id.add continuous_const).continuousOn
      have hcR := (isConnected_tubeNeighborhood
        (isConnected_M2Single 3 R2 (by linarith)) hr').image
        (fun x => x + sh (3 * B)) (continuous_id.add continuous_const).continuousOn
      let pmid : Euclidean 4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![0, R2, 0, 0]
      have hmid : ∀ c0 : ℝ, |c0| = 3 → pmid ∈ tubeNeighborhood (M2Single c0 R2) (1 + ε) := by
        intro c0 hc0
        simp only [tubeNeighborhood, mem_ofPred_eq, infDist_M2Single c0 R2 (by linarith)]
        have hρ : √(pmid 1 ^ 2 + pmid 2 ^ 2) = R2 := by
          simp [pmid, sqrt_sq (by linarith : 0 ≤ R2)]
        have hq : √((pmid 0 - c0) ^ 2 + (R2 - R2) ^ 2 + pmid 3 ^ 2) = 3 := by
          simp [pmid, sqrt_sq_eq_abs, hc0]
        rw [hρ, hq]; norm_num; linarith
      exact ⟨⟨pmid + sh (3 * B), Or.inl ⟨pmid, hmid (-3) (by norm_num), rfl⟩⟩,
        hcL.isPreconnected.union' ⟨pmid + sh (3 * B),
          ⟨pmid, hmid (-3) (by norm_num), rfl⟩, ⟨pmid, hmid 3 (by norm_num), rfl⟩⟩
          hcR.isPreconnected⟩
    exact not_isHomotopyEquivalence_of_components (by norm_num : 4 < 5)
      U5
      (fun a => by fin_cases a <;> first | exact hopen_t _ 1 | exact hopen_sh _ _ 1)
      (fun a => by
        fin_cases a
        · exact isConnected_tubeNeighborhood isConnected_M1 one_pos
        · exact (isConnected_tubeNeighborhood
            (isConnected_M2Single (-3) R2 (by linarith)) one_pos).image
            _ (continuous_id.add continuous_const).continuousOn
        · exact (isConnected_tubeNeighborhood
            (isConnected_M2Single 3 R2 (by linarith)) one_pos).image
            _ (continuous_id.add continuous_const).continuousOn
        · show IsConnected (tubeNeighborhood (K 2) 1)
          rw [show K 2 = _ from rfl, tubeNeighborhood_translate]
          exact (isConnected_tubeNeighborhood (isConnected_M3 R3 (by linarith)) one_pos).image
            _ (continuous_id.add continuous_const).continuousOn
        · show IsConnected (tubeNeighborhood (K 3) 1)
          rw [show K 3 = _ from rfl, tubeNeighborhood_translate]
          exact (isConnected_tubeNeighborhood (isConnected_M3 R3 (by linarith)) one_pos).image
            _ (continuous_id.add continuous_const).continuousOn)
      (fun a b hab => by
        obtain ⟨ia, hia, hsa⟩ := hU5_in a
        obtain ⟨ib, hib, hsb⟩ := hU5_in b
        by_cases hi : ia = ib
        · have h12 : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
            fin_cases a <;> fin_cases b <;> simp_all
          rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hU5_disj12
          · exact hU5_disj12.symm
        · exact (hballs_disj hi).mono
            (hsa.trans (hK_tube_ball ia one_pos (by norm_num)))
            (hsb.trans (hK_tube_ball ib one_pos (by norm_num))))
      (by
        rw [htube_union 1]; ext x; simp only [mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          fin_cases i
          · exact ⟨0, hi⟩
          · rw [hM2_split 1] at hi
            exact hi.elim (fun h => ⟨1, h⟩) (fun h => ⟨2, h⟩)
          · exact ⟨3, hi⟩
          · exact ⟨4, hi⟩
        · rintro ⟨a, ha⟩
          fin_cases a
          · exact ⟨0, ha⟩
          · exact ⟨1, (hM2_split 1).symm ▸ Or.inl ha⟩
          · exact ⟨1, (hM2_split 1).symm ▸ Or.inr ha⟩
          · exact ⟨2, ha⟩
          · exact ⟨3, ha⟩)
      (fun j : Fin 4 => tubeNeighborhood (K j) (1 + ε))
      (fun j => by
        fin_cases j
        · exact isConnected_tubeNeighborhood isConnected_M1 hr'
        · exact hK1_conn
        · rw [show K 2 = _ from rfl, tubeNeighborhood_translate]
          exact (isConnected_tubeNeighborhood (isConnected_M3 R3 (by linarith)) hr').image
            _ (continuous_id.add continuous_const).continuousOn
        · rw [show K 3 = _ from rfl, tubeNeighborhood_translate]
          exact (isConnected_tubeNeighborhood (isConnected_M3 R3 (by linarith)) hr').image
            _ (continuous_id.add continuous_const).continuousOn)
      (htube_union (1 + ε))
      hsub
  · -- `ContDiffAt ℝ ∞ (tubeVolume M) 1`: on `Ioo (1/2) (3/2)`, `tubeVolume M` equals an exact degree-4 polynomial!
    let Vpoly : ℝ → ℝ := fun r =>
      (π * A1 * (1 + r) ^ 2 - π ^ 2 * (1 + r) ^ 4) +
      (16 / 3 * π ^ 2 * R2 * ((2 + r) ^ 3 - (2 - r) ^ 3)) +
      2 * (8 / 3 * π ^ 2 * R3 * ((R3 - 1 + r) ^ 3 - (R3 - 1 - r) ^ 3)) -
      π * A1 * (r - 1) ^ 2 + π ^ 2 * (r - 1) ^ 4
    have hpoly_smooth : ContDiff ℝ ∞ Vpoly := by
      unfold Vpoly; fun_prop
    have hev : tubeVolume M =ᶠ[𝓝 (1 : ℝ)] Vpoly := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2)]
        with r hr
      have hr0 : 0 < r := by linarith [hr.1]
      have hr2 : r < 2 := by linarith [hr.2]
      have hdisj_r : Pairwise (fun i j : Fin 4 =>
          Disjoint (tubeNeighborhood (K i) r) (tubeNeighborhood (K j) r)) :=
        fun i j hij => (hballs_disj hij).mono (hK_tube_ball i hr0 hr2) (hK_tube_ball j hr0 hr2)
      have hm_r : ∀ i, MeasurableSet (tubeNeighborhood (K i) r) :=
        fun i => (isOpen_lt (continuous_infDist_pt (K i)) continuous_const).measurableSet
      have hfin_r : ∀ i, volume (tubeNeighborhood (K i) r) ≠ ⊤ := fun i =>
        ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (hK_tube_ball i hr0 hr2))
      have hvol_sum : tubeVolume M r =
          tubeVolume (K 0) r + tubeVolume (K 1) r + tubeVolume (K 2) r + tubeVolume (K 3) r := by
        have hu : tubeNeighborhood M r =
            ((tubeNeighborhood (K 0) r ∪ tubeNeighborhood (K 1) r) ∪ tubeNeighborhood (K 2) r) ∪
              tubeNeighborhood (K 3) r := by
          rw [htube_union r]; ext x; simp only [mem_iUnion, mem_union]
          refine ⟨fun ⟨i, h⟩ => by
            fin_cases i
            · exact Or.inl (Or.inl (Or.inl h))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr h)
            · exact Or.inr h, fun h => by
            rcases h with ((h | h) | h) | h
            · exact ⟨0, h⟩
            · exact ⟨1, h⟩
            · exact ⟨2, h⟩
            · exact ⟨3, h⟩⟩
        simp only [tubeVolume, Measure.real]
        rw [hu,
          measure_union (Disjoint.union_left (Disjoint.union_left (@hdisj_r 0 3 (by simp))
            (@hdisj_r 1 3 (by simp))) (@hdisj_r 2 3 (by simp))) (hm_r 3),
          measure_union (Disjoint.union_left (@hdisj_r 0 2 (by simp)) (@hdisj_r 1 2 (by simp))) (hm_r 2),
          measure_union (@hdisj_r 0 1 (by simp)) (hm_r 1),
          ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hfin_r 0, hfin_r 1⟩, hfin_r 2⟩) (hfin_r 3),
          ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hfin_r 0, hfin_r 1⟩) (hfin_r 2),
          ENNReal.toReal_add (hfin_r 0) (hfin_r 1)]
      rw [hvol_sum,
        show tubeVolume (K 0) r = tubeVolume M1 r from rfl,
        show tubeVolume (K 1) r = tubeVolume (M2 R2) r from tubeVolume_translate _ _ r,
        show tubeVolume (K 2) r = tubeVolume (M3 R3) r from tubeVolume_translate _ _ r,
        show tubeVolume (K 3) r = tubeVolume (M3 R3) r from tubeVolume_translate _ _ r,
        tubeVolume_M1 r hr, tubeVolume_M2 R2 r (by linarith) hr,
        tubeVolume_M3 R3 r (by linarith) hr]
      have h12 : 12 * π ^ 2 * R2 = π * A1 := by
        simp only [R2]; field_simp [pi_pos.ne']
      have hR3_eq : R3 = 2 * R2 := rfl
      simp only [Vpoly, A1]
      rcases lt_trichotomy r 1 with hlt | rfl | hgt
      · rw [if_pos hlt, if_neg (by linarith), if_neg (by linarith)]; ring
      · rw [if_neg (lt_irrefl 1), if_neg (lt_irrefl 1), if_neg (lt_irrefl 1)]; ring
      · rw [if_neg (by linarith), if_pos hgt, if_pos hgt, hR3_eq]
        linear_combination -(r - 1) ^ 2 * h12
    exact hpoly_smooth.contDiffAt.congr_of_eventuallyEq hev

end OMA.P_mo_448377

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448377.main) := by
  intro hmain
  obtain ⟨M, hM, hS, hsmooth⟩ := OMA.P_mo_448377.exists_counterexample
  exact hmain 4 3 M hM 1 one_pos hS hsmooth
