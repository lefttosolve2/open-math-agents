import OMAStatements.S_mo_427117

namespace OMA.S_mo_427117

open scoped Manifold ContDiff Topology

section InnerProducts

variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem exists_linearIsometry_of_gram_eq [FiniteDimensional ℝ V]
    (f g : X → V) (h : ∀ x y, inner ℝ (f x) (f y) = inner ℝ (g x) (g y)) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, ∀ x, Q (f x) = g x := by
  let S : Submodule ℝ (V × V) := Submodule.span ℝ (Set.range fun x => (f x, g x))
  have hin (x : X) : (f x, g x) ∈ S := Submodule.subset_span ⟨x, rfl⟩
  have hinner : ∀ (z w : V × V), z ∈ S → w ∈ S →
      inner ℝ z.1 w.1 = inner ℝ z.2 w.2 := by
    intro z w hz hw
    refine Submodule.span_induction (p := fun z _ => inner ℝ z.1 w.1 = inner ℝ z.2 w.2)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, rfl⟩
      refine Submodule.span_induction (p := fun w _ => inner ℝ (f x) w.1 = inner ℝ (g x) w.2)
        ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨y, rfl⟩
        exact h x y
      · simp
      · intro u v _ _ hu hv
        simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hu, hv]
      · intro a u _ hu
        simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, hu]
    · simp
    · intro u v _ _ hu hv
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left, hu, hv]
    · intro a u _ hu
      simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, hu]
  let p : S →ₗ[ℝ] V := (LinearMap.fst ℝ V V).comp S.subtype
  let q : S →ₗ[ℝ] V := (LinearMap.snd ℝ V V).comp S.subtype
  have hp : Function.Injective p := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hz₁ : (z : V × V).1 = 0 := hz
    have hz₂ : inner ℝ (z : V × V).2 (z : V × V).2 = 0 := by
      rw [← hinner z z z.property z.property, hz₁, inner_zero_left]
    apply Subtype.ext
    exact Prod.ext hz₁ (inner_self_eq_zero.mp hz₂)
  let e := LinearEquiv.ofInjective p hp
  let L : p.range →ₗ[ℝ] V := q.comp e.symm.toLinearMap
  have hLinner (x y : p.range) : inner ℝ (L x) (L y) = inner ℝ x y := by
    have hex (u : p.range) : (e.symm u : V × V).1 = (u : V) :=
      congrArg Subtype.val (e.apply_symm_apply u)
    change inner ℝ (e.symm x : V × V).2 (e.symm y : V × V).2 = inner ℝ (x : V) (y : V)
    rw [← hex x, ← hex y]
    exact (hinner (e.symm x) (e.symm y) (e.symm x).property (e.symm y).property).symm
  let P : p.range →ₗᵢ[ℝ] V := L.isometryOfInner hLinner
  let Q := P.extend
  have hsurj : Function.Surjective Q :=
    (LinearMap.injective_iff_surjective (f := Q.toLinearMap)).mp Q.injective
  refine ⟨LinearIsometryEquiv.ofSurjective Q hsurj, ?_⟩
  intro x
  let z : S := ⟨(f x, g x), hin x⟩
  change Q (e z : V) = q z
  rw [LinearIsometry.extend_apply]
  change q (e.symm (e z)) = q z
  rw [e.symm_apply_apply]

theorem centeredGram_eq_iff_euclidean_motion [FiniteDimensional ℝ V]
    (b : X) (f g : X → V) :
    centeredGram b f = centeredGram b g ↔
      ∃ (Q : V ≃ₗᵢ[ℝ] V) (t : V), ∀ x, g x = Q (f x) + t := by
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ := exists_linearIsometry_of_gram_eq
      (fun x => f x - f b) (fun x => g x - g b) (fun x y => congrFun (congrFun h x) y)
    refine ⟨Q, g b - Q (f b), fun x => ?_⟩
    have hx := hQ x
    rw [map_sub] at hx
    calc
      g x = g x - g b + g b := by abel
      _ = Q (f x) + (g b - Q (f b)) := by rw [← hx]; abel
  · rintro ⟨Q, t, ht⟩
    funext x y
    simp only [centeredGram, ht, add_sub_add_right_eq_sub, ← map_sub, Q.inner_map_map]

theorem exists_section_reconstruction [FiniteDimensional ℝ V] (b : X) (f : X → V) :
    ∃ (m : ℕ) (a : Fin m → X) (L : (Fin m → ℝ) →L[ℝ] V),
      m ≤ Module.finrank ℝ V ∧ ∀ x, L (sections (centeredGram b f) a x) = f x - f b := by
  classical
  let z (x : X) := f x - f b
  let S : Submodule ℝ V := Submodule.span ℝ (Set.range z)
  obtain ⟨t, ht, hcard, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ (Set.range z)
  let e : Fin t.card ≃ ↥t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  have ha (i : Fin t.card) : ∃ x : X, z x = (e i : V) := ht (e i).property
  choose a ha_eq using ha
  let p : S →ₗ[ℝ] (Fin t.card → ℝ) :=
    LinearMap.pi fun i => (innerSL ℝ (z (a i))).toLinearMap.comp S.subtype
  have hp : p.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hz (i : Fin t.card) : inner ℝ (z (a i)) (x : V) = 0 := congrFun hx i
    have hor (w : V) (hw : w ∈ S) : inner ℝ w (x : V) = 0 := by
      change w ∈ Submodule.span ℝ (Set.range z) at hw
      rw [← hspan] at hw
      refine Submodule.span_induction (p := fun w _ => inner ℝ w (x : V) = 0) ?_ ?_ ?_ ?_ hw
      · intro v hv
        obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
        rw [← show z (a i) = v from (ha_eq i).trans (congrArg Subtype.val hi)]
        exact hz i
      · simp
      · intro u v _ _ hu hv
        rw [inner_add_left, hu, hv, add_zero]
      · intro c u _ hu
        rw [inner_smul_left, hu, mul_zero]
    exact Subtype.ext (inner_self_eq_zero.mp (hor x x.property))
  let L : (Fin t.card → ℝ) →L[ℝ] V := (S.subtype.comp p.leftInverse).toContinuousLinearMap
  refine ⟨t.card, a, L, hcard.trans_le S.finrank_le, ?_⟩
  intro x
  let w : S := ⟨z x, Submodule.subset_span ⟨x, rfl⟩⟩
  change ((p.leftInverse (p w) : S) : V) = z x
  rw [LinearMap.leftInverse_apply_of_inj hp]

end InnerProducts

section Topology

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [TopologicalSpace X] in
theorem chordSq_eq_dist {K : X → X → ℝ} {F : X → V}
    (hK : ∀ x y, K x y = inner ℝ (F x) (F y)) (x y : X) :
    chordSq K x y = dist (F x) (F y) ^ 2 := by
  simp only [chordSq, hK, dist_eq_norm, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right]
  rw [real_inner_comm (F y) (F x)]
  ring

theorem hasKernelTopology_iff_isEmbedding {K : X → X → ℝ} {F : X → V}
    (hK : ∀ x y, K x y = inner ℝ (F x) (F y)) (hF : Continuous F) :
    HasKernelTopology K ↔ Topology.IsEmbedding F := by
  simp only [HasKernelTopology, chordSq_eq_dist hK, sq_eq_zero_iff, dist_eq_zero]
  constructor
  · rintro ⟨hinj, hlocal⟩
    refine ⟨?_, fun _ _ heq => hinj _ _ heq⟩
    refine ⟨TopologicalSpace.ext (funext fun U => propext ?_)⟩
    rw [isOpen_induced_iff]
    constructor
    · intro hU
      let W : Set V := ⋃ (q : {q : X × ℝ // q.1 ∈ U ∧ 0 < q.2 ∧
          ∀ y, dist (F q.1) (F y) ^ 2 < q.2 ^ 2 → y ∈ U}),
            Metric.ball (F q.val.1) q.val.2
      refine ⟨W, isOpen_iUnion fun _ => Metric.isOpen_ball, ?_⟩
      ext y
      change F y ∈ W ↔ y ∈ U
      constructor
      · intro hy
        obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hy
        have hd : dist (F y) (F q.val.1) < q.val.2 := Metric.mem_ball.mp hq
        rw [dist_comm] at hd
        exact q.property.2.2 y (by nlinarith [dist_nonneg (x := F q.val.1) (y := F y)])
      · intro hy
        obtain ⟨r, hr, hsub⟩ := hlocal y U hU hy
        exact Set.mem_iUnion.mpr ⟨⟨(y, r), hy, hr, hsub⟩, Metric.mem_ball_self hr⟩
    · rintro ⟨W, hW, rfl⟩
      exact hW.preimage hF
  · intro h
    refine ⟨fun _ _ heq => h.injective heq, ?_⟩
    intro x U hU hx
    obtain ⟨W, hW, rfl⟩ := h.isInducing.isOpen_iff.mp hU
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW (F x) hx
    refine ⟨r, hr, fun y hy => hsub (Metric.mem_ball.mpr ?_)⟩
    rw [dist_comm]
    nlinarith [dist_nonneg (x := F x) (y := F y)]

end Topology

section Manifold

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (g : Bundle.ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

omit [IsManifold I ∞ M] [FiniteDimensional ℝ V] in
private theorem mfderiv_clm_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : W →L[ℝ] V) {F : M → W} (hF : ContMDiff I 𝓘(ℝ, W) ∞ F) (x : M) :
    mfderiv I 𝓘(ℝ, V) (L ∘ F) x = L.comp (mfderiv I 𝓘(ℝ, W) F x) := by
  exact ((L.hasFDerivAt.hasMFDerivAt).comp x
    ((hF.mdifferentiable (by simp)) x).hasMFDerivAt).mfderiv

theorem isNashKernel_iff (b : M) (K : M → M → ℝ) :
    IsNashKernel (V := V) I g b K ↔
      ∃ F : M → V, IsSmoothIsometricEmbedding I g F ∧ centeredGram b F = K := by
  constructor
  · rintro ⟨hzero, htop, m, a, L, _, hfac, hs, hg⟩
    let F : M → V := L ∘ sections K a
    have hFb : F b = 0 := inner_self_eq_zero.mp ((hfac b b).symm.trans (hzero b))
    have hFs : ContMDiff I 𝓘(ℝ, V) ∞ F := L.contMDiff.comp hs
    refine ⟨F, ⟨hFs, (hasKernelTopology_iff_isEmbedding hfac hFs.continuous).mp htop,
      ?_⟩, ?_⟩
    · intro x u v
      rw [mfderiv_clm_comp I L hs x]
      exact hg x u v
    · funext x y
      simpa only [centeredGram, hFb, sub_zero, F, Function.comp_apply] using (hfac x y).symm
  · rintro ⟨F, ⟨hFs, hFe, hFg⟩, rfl⟩
    let Z (x : M) := F x - F b
    have hZs : ContMDiff I 𝓘(ℝ, V) ∞ Z := hFs.sub contMDiff_const
    have hZe : Topology.IsEmbedding Z :=
      (Homeomorph.subRight (F b)).isEmbedding.comp hFe
    have hZder (x : M) : mfderiv I 𝓘(ℝ, V) Z x = mfderiv I 𝓘(ℝ, V) F x := by
      change mfderiv I 𝓘(ℝ, V) (F - fun _ => F b) x = mfderiv I 𝓘(ℝ, V) F x
      rw [mfderiv_sub ((hFs.mdifferentiable (by simp)) x) mdifferentiableAt_const]
      simp only [mfderiv_const]
      exact sub_zero _
    obtain ⟨m, a, L, hm, hL⟩ := exists_section_reconstruction b F
    let P : V →L[ℝ] (Fin m → ℝ) :=
      ContinuousLinearMap.pi fun i => innerSL ℝ (Z (a i))
    have hsec : sections (centeredGram b F) a = P ∘ Z := rfl
    have hs : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ (sections (centeredGram b F) a) := by
      rw [hsec]
      exact P.contMDiff.comp hZs
    refine ⟨fun x => by simp [centeredGram],
      (hasKernelTopology_iff_isEmbedding (F := Z) (fun _ _ => rfl) hZs.continuous).mpr hZe,
      m, a, L, hm, ?_, hs, ?_⟩
    · intro x y
      change inner ℝ (Z x) (Z y) = _
      rw [hL x, hL y]
    · intro x u v
      have heq : L ∘ sections (centeredGram b F) a = Z := funext hL
      have hder := mfderiv_clm_comp I L hs x
      rw [heq, hZder x] at hder
      have happly (w : TangentSpace I x) :
          L (mfderiv I 𝓘(ℝ, Fin m → ℝ) (sections (centeredGram b F) a) x w) =
            (mfderiv I 𝓘(ℝ, V) F x w : V) := DFunLike.congr_fun hder.symm w
      rw [happly u, happly v]
      exact hFg x u v

end Manifold

end OMA.S_mo_427117

open OMA.S_mo_427117

theorem OMA.solution : type_of% @OMA.S_mo_427117.main := by
  intro E H M _ _ _ I _ _ _ g n b
  exact ⟨fun K => isNashKernel_iff I g b K, centeredGram_eq_iff_euclidean_motion b⟩
