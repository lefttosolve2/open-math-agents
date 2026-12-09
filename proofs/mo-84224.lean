import OMAStatements.S_mo_84224

open OMA.S_mo_84224
open scoped Manifold ContDiff
open Set

/-- A smooth map with derivative the identity at `a` is, on a small open neighbourhood of `a`
inside `U`, a partial diffeomorphism. -/
lemma mo84224_loc_diffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {g : E → E}
    (hg : ContDiffOn ℝ ∞ g U) {a : E} (ha : a ∈ U)
    (hg' : HasFDerivAt g (ContinuousLinearMap.id ℝ E) a) :
    ∃ Θ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞, a ∈ Θ.source ∧ Θ.source ⊆ U ∧
      ∀ x ∈ Θ.source, Θ x = g x := by
  have hga : ContDiffAt ℝ ∞ g a := hg.contDiffAt (hU.mem_nhds ha)
  have hf' : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) a := by
    simpa using hg'
  set h : OpenPartialHomeomorph E E := hga.toOpenPartialHomeomorph g hf' (by simp) with hh
  have hcont : ContinuousOn (fderiv ℝ g) U :=
    hg.continuousOn_fderiv_of_isOpen hU (by simp)
  have hW : IsOpen (U ∩ fderiv ℝ g ⁻¹' range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)) :=
    hcont.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  set h' : OpenPartialHomeomorph E E := h.restrOpen _ hW with hh'
  have hsrc : h'.source = h.source ∩ (U ∩ fderiv ℝ g ⁻¹' range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)) :=
    rfl
  have hfun : ∀ x, h' x = g x := fun x => rfl
  have ha' : a ∈ h'.source := by
    refine ⟨hga.mem_toOpenPartialHomeomorph_source hf' (by simp), ha, ?_⟩
    simp only [mem_preimage]
    rw [hf'.fderiv]
    exact ⟨_, rfl⟩
  have hsub : h'.source ⊆ U := fun x hx => hx.2.1
  refine ⟨{ toPartialEquiv := h'.toPartialEquiv
            open_source := h'.open_source
            open_target := h'.open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ha', hsub, fun x _ => hfun x⟩
  · have : ContDiffOn ℝ ∞ (h' : E → E) h'.source := by
      have : (h' : E → E) = g := funext hfun
      rw [this]
      exact hg.mono hsub
    exact this.contMDiffOn
  · have : ContDiffOn ℝ ∞ h'.symm h'.target := by
      intro b hb
      have hx : h'.symm b ∈ h'.source := h'.map_target hb
      obtain ⟨e, he⟩ := hx.2.2
      have hdiff : DifferentiableAt ℝ g (h'.symm b) :=
        (hg.contDiffAt (hU.mem_nhds hx.2.1)).differentiableAt (by simp)
      have hd : HasFDerivAt g (e : E →L[ℝ] E) (h'.symm b) := by
        rw [he]; exact hdiff.hasFDerivAt
      have hc : ContDiffAt ℝ ∞ (h' : E → E) (h'.symm b) := by
        have : (h' : E → E) = g := funext hfun
        rw [this]; exact hg.contDiffAt (hU.mem_nhds hx.2.1)
      exact (h'.contDiffAt_symm hb hd hc).contDiffWithinAt
    exact this.contMDiffOn

/-- Slice lemma: a smooth map with surjective derivative has, near the point, a chart
straightening its zero set to a linear subspace. -/
lemma mo84224_slice {E F2 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F2] [NormedSpace ℝ F2]
    {U : Set E} (hU : IsOpen U) {G : E → F2} (hG : ContDiffOn ℝ ∞ G U) {a : E} (ha : a ∈ U)
    {L : E →L[ℝ] F2} (hL : HasFDerivAt G L a) (hsurj : Function.Surjective L) :
    ∃ (Θ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) (K : Submodule ℝ E),
      a ∈ Θ.source ∧ Θ.source ⊆ U ∧ ∀ x ∈ Θ.source, (G x = 0 ↔ Θ x ∈ K) := by
  have hF2 : FiniteDimensional ℝ F2 := Module.Finite.of_surjective (L : E →ₗ[ℝ] F2) hsurj
  obtain ⟨s0, hs0⟩ := LinearMap.exists_rightInverse_of_surjective (L : E →ₗ[ℝ] F2)
    (LinearMap.range_eq_top.mpr hsurj)
  let s : F2 →L[ℝ] E := LinearMap.toContinuousLinearMap s0
  have hs : ∀ w, L (s w) = w := fun w => by
    exact LinearMap.congr_fun hs0 w
  let g : E → E := fun x => x + s (G x - L x)
  have hgd : ContDiffOn ℝ ∞ g U := by
    refine contDiffOn_id.add (s.contDiff.comp_contDiffOn (hG.sub ?_))
    exact L.contDiff.contDiffOn
  have hg' : HasFDerivAt g (ContinuousLinearMap.id ℝ E) a := by
    have h1 : HasFDerivAt (fun x => G x - L x) (L - L) a := hL.sub L.hasFDerivAt
    have h2 := (s.hasFDerivAt.comp a h1)
    have h3 := (hasFDerivAt_id a).add h2
    have h4 : (ContinuousLinearMap.id ℝ E + s ∘SL (L - L)) = ContinuousLinearMap.id ℝ E := by
      simp
    rw [h4] at h3
    exact h3
  obtain ⟨Θ, h1, h2, h3⟩ := mo84224_loc_diffeo hU hgd ha hg'
  refine ⟨Θ, LinearMap.ker (L : E →ₗ[ℝ] F2), h1, h2, fun x hx => ?_⟩
  rw [h3 x hx, LinearMap.mem_ker]
  simp only [ContinuousLinearMap.coe_coe, g, map_add, hs]
  simp


/-- Chart representative of a smooth map is smooth on an open set of the chart. -/
lemma mo84224_chart {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f : M → N) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (x : M) (y : N) :
    IsOpen ((extChartAt 𝓘(ℝ, E) x).target ∩
        (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' (f ⁻¹' (extChartAt 𝓘(ℝ, F) y).source)) ∧
      ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, F) y ∘ f ∘ (extChartAt 𝓘(ℝ, E) x).symm)
        ((extChartAt 𝓘(ℝ, E) x).target ∩
          (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' (f ⁻¹' (extChartAt 𝓘(ℝ, F) y).source)) := by
  constructor
  · have hc : ContinuousOn (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x).target :=
      hf.continuous.comp_continuousOn (continuousOn_extChartAt_symm x)
    exact hc.isOpen_inter_preimage (isOpen_extChartAt_target x) (isOpen_extChartAt_source y)
  · have := ((contMDiffOn_iff (s := (univ : Set M))).mp hf.contMDiffOn).2 x y
    simpa using this

lemma mo84224_deriv {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f : M → N) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (x : M) (y : N) (hy : f x = y) :
    HasFDerivAt (extChartAt 𝓘(ℝ, F) y ∘ f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (tder f x)
      (extChartAt 𝓘(ℝ, E) x x) := by
  subst hy
  have hm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x := (hf x).mdifferentiableAt (by simp)
  have h1 := hm.differentiableWithinAt_writtenInExtChartAt
  have h2 := hm.mfderiv
  rw [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] at h1
  rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ] at h2
  have h3 : tder f x = fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) x f)
      (extChartAt 𝓘(ℝ, E) x x) := h2
  rw [h3]
  exact h1.hasFDerivAt


lemma mo84224_comp_fst {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : E₁ → F} {A : E₁ →L[ℝ] F} {a : E₁ × E₂} (h : HasFDerivAt D A a.1) :
    HasFDerivAt (fun x : E₁ × E₂ => D x.1) (A.comp (ContinuousLinearMap.fst ℝ E₁ E₂)) a :=
  h.comp a hasFDerivAt_fst

lemma mo84224_comp_snd {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : E₂ → F} {A : E₂ →L[ℝ] F} {a : E₁ × E₂} (h : HasFDerivAt D A a.2) :
    HasFDerivAt (fun x : E₁ × E₂ => D x.2) (A.comp (ContinuousLinearMap.snd ℝ E₁ E₂)) a :=
  h.comp a hasFDerivAt_snd

noncomputable def mo84224_L {E₁ E₂ E₃ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A₁ : E₁ →L[ℝ] F) (A₂ : E₂ →L[ℝ] F) (A₃ : E₃ →L[ℝ] F) : E₁ × E₂ × E₃ →L[ℝ] F × F :=
  ((A₁.comp (ContinuousLinearMap.fst ℝ E₁ (E₂ × E₃))) -
        (A₂.comp ((ContinuousLinearMap.fst ℝ E₂ E₃).comp
          (ContinuousLinearMap.snd ℝ E₁ (E₂ × E₃))))).prod
      ((A₂.comp ((ContinuousLinearMap.fst ℝ E₂ E₃).comp
          (ContinuousLinearMap.snd ℝ E₁ (E₂ × E₃)))) -
        (A₃.comp ((ContinuousLinearMap.snd ℝ E₂ E₃).comp
          (ContinuousLinearMap.snd ℝ E₁ (E₂ × E₃)))))

lemma mo84224_L_apply {E₁ E₂ E₃ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A₁ : E₁ →L[ℝ] F) (A₂ : E₂ →L[ℝ] F) (A₃ : E₃ →L[ℝ] F) (v : E₁ × E₂ × E₃) :
    mo84224_L A₁ A₂ A₃ v = (A₁ v.1 - A₂ v.2.1, A₂ v.2.1 - A₃ v.2.2) := rfl

lemma mo84224_surj {E₁ E₂ E₃ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A₁ : E₁ →L[ℝ] F) (A₂ : E₂ →L[ℝ] F) (A₃ : E₃ →L[ℝ] F)
    (h : ∀ w : F × F × F, ∃ (v₁ : E₁) (v₂ : E₂) (v₃ : E₃) (t : F),
        (A₁ v₁ + t, A₂ v₂ + t, A₃ v₃ + t) = w) :
    Function.Surjective (mo84224_L A₁ A₂ A₃) := by
  rintro ⟨w₁, w₂⟩
  obtain ⟨v₁, v₂, v₃, t, ht⟩ := h (w₁, 0, -w₂)
  simp only [Prod.mk.injEq] at ht
  obtain ⟨t1, t2, t3⟩ := ht
  refine ⟨(v₁, v₂, v₃), ?_⟩
  rw [mo84224_L_apply]
  simp only [Prod.mk.injEq]
  have e2 : A₂ v₂ = -t := by rw [eq_neg_iff_add_eq_zero]; exact t2
  have e1 : A₁ v₁ = w₁ - t := by rw [eq_sub_iff_add_eq]; exact t1
  have e3 : A₃ v₃ = -w₂ - t := by rw [eq_sub_iff_add_eq]; exact t3
  rw [e1, e2, e3]
  constructor
  · abel
  · abel

lemma mo84224_main
    {E₁ E₂ E₃ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M₁ M₂ M₃ N : Type*}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℝ, E₁) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℝ, E₂) ∞ M₂]
    [TopologicalSpace M₃] [ChartedSpace E₃ M₃] [IsManifold 𝓘(ℝ, E₃) ∞ M₃]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f₁ : M₁ → N) (f₂ : M₂ → N) (f₃ : M₃ → N)
    (hf₁ : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, F) ∞ f₁)
    (hf₂ : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, F) ∞ f₂)
    (hf₃ : ContMDiff 𝓘(ℝ, E₃) 𝓘(ℝ, F) ∞ f₃)
    (htrans : ∀ (x₁ : M₁) (x₂ : M₂) (x₃ : M₃), f₁ x₁ = f₂ x₂ → f₂ x₂ = f₃ x₃ →
      ∀ w : F × F × F, ∃ (v₁ : E₁) (v₂ : E₂) (v₃ : E₃) (t : F),
        (tder f₁ x₁ v₁ + t, tder f₂ x₂ v₂ + t, tder f₃ x₃ v₃ + t) = w)
    (p : M₁ × M₂ × M₃) (hp : p ∈ {p : M₁ × M₂ × M₃ | f₁ p.1 = f₂ p.2.1 ∧ f₂ p.2.1 = f₃ p.2.2}) :
    ∃ Φ : PartialDiffeomorph (𝓘(ℝ, E₁).prod (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₃))) 𝓘(ℝ, E₁ × E₂ × E₃)
          (M₁ × M₂ × M₃) (E₁ × E₂ × E₃) ∞,
        p ∈ Φ.source ∧ ∃ K : Submodule ℝ (E₁ × E₂ × E₃), ∀ q ∈ Φ.source,
          (f₁ q.1 = f₂ q.2.1 ∧ f₂ q.2.1 = f₃ q.2.2) ↔ Φ q ∈ K := by
  obtain ⟨x₁, x₂, x₃⟩ := p
  obtain ⟨h12, h23⟩ := hp
  simp only at h12 h23
  have h13 : f₃ x₃ = f₁ x₁ := by rw [← h23, ← h12]
  have h22 : f₂ x₂ = f₁ x₁ := h12.symm
  set y : N := f₁ x₁ with hy
  -- charts
  obtain ⟨hU₁, hD₁⟩ := mo84224_chart f₁ hf₁ x₁ y
  obtain ⟨hU₂, hD₂⟩ := mo84224_chart f₂ hf₂ x₂ y
  obtain ⟨hU₃, hD₃⟩ := mo84224_chart f₃ hf₃ x₃ y
  have hd₁ := mo84224_deriv f₁ hf₁ x₁ y rfl
  have hd₂ := mo84224_deriv f₂ hf₂ x₂ y h22
  have hd₃ := mo84224_deriv f₃ hf₃ x₃ y h13
  set U₁ := (extChartAt 𝓘(ℝ, E₁) x₁).target ∩
    (extChartAt 𝓘(ℝ, E₁) x₁).symm ⁻¹' (f₁ ⁻¹' (extChartAt 𝓘(ℝ, F) y).source) with hU₁def
  set U₂ := (extChartAt 𝓘(ℝ, E₂) x₂).target ∩
    (extChartAt 𝓘(ℝ, E₂) x₂).symm ⁻¹' (f₂ ⁻¹' (extChartAt 𝓘(ℝ, F) y).source) with hU₂def
  set U₃ := (extChartAt 𝓘(ℝ, E₃) x₃).target ∩
    (extChartAt 𝓘(ℝ, E₃) x₃).symm ⁻¹' (f₃ ⁻¹' (extChartAt 𝓘(ℝ, F) y).source) with hU₃def
  set D₁ := extChartAt 𝓘(ℝ, F) y ∘ f₁ ∘ (extChartAt 𝓘(ℝ, E₁) x₁).symm with hD₁def
  set D₂ := extChartAt 𝓘(ℝ, F) y ∘ f₂ ∘ (extChartAt 𝓘(ℝ, E₂) x₂).symm with hD₂def
  set D₃ := extChartAt 𝓘(ℝ, F) y ∘ f₃ ∘ (extChartAt 𝓘(ℝ, E₃) x₃).symm with hD₃def
  let G : E₁ × E₂ × E₃ → F × F := fun a => (D₁ a.1 - D₂ a.2.1, D₂ a.2.1 - D₃ a.2.2)
  let a₀ : E₁ × E₂ × E₃ :=
    (extChartAt 𝓘(ℝ, E₁) x₁ x₁, extChartAt 𝓘(ℝ, E₂) x₂ x₂, extChartAt 𝓘(ℝ, E₃) x₃ x₃)
  let U : Set (E₁ × E₂ × E₃) := U₁ ×ˢ (U₂ ×ˢ U₃)
  have hU : IsOpen U := hU₁.prod (hU₂.prod hU₃)
  have hmapsτ : ∀ a ∈ U, a.2 ∈ U₂ ×ˢ U₃ := fun a ha => ha.2
  have hGd : ContDiffOn ℝ ∞ G U := by
    have e1 : ContDiffOn ℝ ∞ (fun a : E₁ × E₂ × E₃ => D₁ a.1) U :=
      hD₁.comp contDiffOn_fst (fun a ha => ha.1)
    have e2 : ContDiffOn ℝ ∞ (fun a : E₁ × E₂ × E₃ => D₂ a.2.1) U :=
      hD₂.comp (contDiffOn_fst.comp contDiffOn_snd hmapsτ) (fun a ha => ha.2.1)
    have e3 : ContDiffOn ℝ ∞ (fun a : E₁ × E₂ × E₃ => D₃ a.2.2) U :=
      hD₃.comp (contDiffOn_snd.comp contDiffOn_snd hmapsτ) (fun a ha => ha.2.2)
    exact (e1.sub e2).prodMk (e2.sub e3)
  have hmem₁ : extChartAt 𝓘(ℝ, E₁) x₁ x₁ ∈ U₁ := by
    refine ⟨(extChartAt 𝓘(ℝ, E₁) x₁).map_source (mem_extChartAt_source x₁), ?_⟩
    simp only [mem_preimage, PartialEquiv.left_inv _ (mem_extChartAt_source x₁)]
    exact mem_extChartAt_source y
  have hmem₂ : extChartAt 𝓘(ℝ, E₂) x₂ x₂ ∈ U₂ := by
    refine ⟨(extChartAt 𝓘(ℝ, E₂) x₂).map_source (mem_extChartAt_source x₂), ?_⟩
    simp only [mem_preimage, PartialEquiv.left_inv _ (mem_extChartAt_source x₂)]
    rw [h22]; exact mem_extChartAt_source y
  have hmem₃ : extChartAt 𝓘(ℝ, E₃) x₃ x₃ ∈ U₃ := by
    refine ⟨(extChartAt 𝓘(ℝ, E₃) x₃).map_source (mem_extChartAt_source x₃), ?_⟩
    simp only [mem_preimage, PartialEquiv.left_inv _ (mem_extChartAt_source x₃)]
    rw [h13]; exact mem_extChartAt_source y
  have ha₀ : a₀ ∈ U := ⟨hmem₁, hmem₂, hmem₃⟩
  let L : E₁ × E₂ × E₃ →L[ℝ] F × F := mo84224_L (tder f₁ x₁) (tder f₂ x₂) (tder f₃ x₃)
  have hL : HasFDerivAt G L a₀ := by
    have e1 : HasFDerivAt (fun a : E₁ × E₂ × E₃ => D₁ a.1)
        ((tder f₁ x₁).comp (ContinuousLinearMap.fst ℝ E₁ (E₂ × E₃))) a₀ :=
      mo84224_comp_fst hd₁
    have e2 : HasFDerivAt (fun a : E₁ × E₂ × E₃ => D₂ a.2.1)
        ((tder f₂ x₂).comp ((ContinuousLinearMap.fst ℝ E₂ E₃).comp
          (ContinuousLinearMap.snd ℝ E₁ (E₂ × E₃)))) a₀ :=
      mo84224_comp_snd (mo84224_comp_fst (a := a₀.2) hd₂)
    have e3 : HasFDerivAt (fun a : E₁ × E₂ × E₃ => D₃ a.2.2)
        ((tder f₃ x₃).comp ((ContinuousLinearMap.snd ℝ E₂ E₃).comp
          (ContinuousLinearMap.snd ℝ E₁ (E₂ × E₃)))) a₀ :=
      mo84224_comp_snd (mo84224_comp_snd (a := a₀.2) hd₃)
    exact (e1.sub e2).prodMk (e2.sub e3)
  have hsurj : Function.Surjective L := mo84224_surj _ _ _ (htrans x₁ x₂ x₃ h12 h23)
  obtain ⟨Θ, K, hΘa, hΘU, hΘ⟩ := mo84224_slice hU hGd ha₀ hL hsurj
  have hΨ_apply : ∀ q : M₁ × M₂ × M₃, extChartAt (𝓘(ℝ, E₁).prod (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₃)))
      (x₁, x₂, x₃) q = (extChartAt 𝓘(ℝ, E₁) x₁ q.1, extChartAt 𝓘(ℝ, E₂) x₂ q.2.1,
        extChartAt 𝓘(ℝ, E₃) x₃ q.2.2) := by
    intro q
    simp only [extChartAt_prod]
    rfl
  have hΨ_source : (extChartAt (𝓘(ℝ, E₁).prod (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₃))) (x₁, x₂, x₃)).source =
      (extChartAt 𝓘(ℝ, E₁) x₁).source ×ˢ ((extChartAt 𝓘(ℝ, E₂) x₂).source ×ˢ
        (extChartAt 𝓘(ℝ, E₃) x₃).source) := by
    simp only [extChartAt_prod, PartialEquiv.prod_source]
  let Ψ : PartialDiffeomorph (𝓘(ℝ, E₁).prod (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₃))) 𝓘(ℝ, E₁ × E₂ × E₃)
      (M₁ × M₂ × M₃) (E₁ × E₂ × E₃) ∞ :=
    { toPartialEquiv := extChartAt (𝓘(ℝ, E₁).prod (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₃))) (x₁, x₂, x₃)
      open_source := isOpen_extChartAt_source _
      open_target := isOpen_extChartAt_target _
      contMDiffOn_toFun := by rw [extChartAt_source]; exact contMDiffOn_extChartAt
      contMDiffOn_invFun := contMDiffOn_extChartAt_symm _ }
  refine ⟨Ψ.trans Θ, ?_, K, ?_⟩
  · show (x₁, x₂, x₃) ∈ (Ψ.toPartialEquiv.trans Θ.toPartialEquiv).source
    rw [PartialEquiv.trans_source]
    refine ⟨mem_extChartAt_source _, ?_⟩
    show Ψ.toPartialEquiv (x₁, x₂, x₃) ∈ Θ.source
    have : Ψ.toPartialEquiv (x₁, x₂, x₃) = a₀ := hΨ_apply _
    rw [this]
    exact hΘa
  · intro q hq
    have hq' : q ∈ (Ψ.toPartialEquiv.trans Θ.toPartialEquiv).source := hq
    rw [PartialEquiv.trans_source] at hq'
    obtain ⟨hq1, hq2⟩ := hq'
    have hq1' : q ∈ (extChartAt 𝓘(ℝ, E₁) x₁).source ×ˢ ((extChartAt 𝓘(ℝ, E₂) x₂).source ×ˢ
        (extChartAt 𝓘(ℝ, E₃) x₃).source) := by rw [← hΨ_source]; exact hq1
    have hq2' : (extChartAt 𝓘(ℝ, E₁) x₁ q.1, extChartAt 𝓘(ℝ, E₂) x₂ q.2.1,
        extChartAt 𝓘(ℝ, E₃) x₃ q.2.2) ∈ Θ.source := by
      have : Ψ.toPartialEquiv q ∈ Θ.source := hq2
      rwa [show Ψ.toPartialEquiv q = _ from hΨ_apply q] at this
    obtain ⟨u1, u2, u3⟩ := hΘU hq2'
    have k1 : f₁ q.1 ∈ (extChartAt 𝓘(ℝ, F) y).source := by
      have := u1.2
      simp only [mem_preimage, PartialEquiv.left_inv _ hq1'.1] at this
      exact this
    have k2 : f₂ q.2.1 ∈ (extChartAt 𝓘(ℝ, F) y).source := by
      have := u2.2
      simp only [mem_preimage, PartialEquiv.left_inv _ hq1'.2.1] at this
      exact this
    have k3 : f₃ q.2.2 ∈ (extChartAt 𝓘(ℝ, F) y).source := by
      have := u3.2
      simp only [mem_preimage, PartialEquiv.left_inv _ hq1'.2.2] at this
      exact this
    have hGq : G (extChartAt 𝓘(ℝ, E₁) x₁ q.1, extChartAt 𝓘(ℝ, E₂) x₂ q.2.1,
        extChartAt 𝓘(ℝ, E₃) x₃ q.2.2) =
        (extChartAt 𝓘(ℝ, F) y (f₁ q.1) - extChartAt 𝓘(ℝ, F) y (f₂ q.2.1),
          extChartAt 𝓘(ℝ, F) y (f₂ q.2.1) - extChartAt 𝓘(ℝ, F) y (f₃ q.2.2)) := by
      simp only [G, hD₁def, hD₂def, hD₃def, Function.comp_apply,
        PartialEquiv.left_inv _ hq1'.1, PartialEquiv.left_inv _ hq1'.2.1,
        PartialEquiv.left_inv _ hq1'.2.2]
    have hiff := hΘ _ hq2'
    have hΦq : (Ψ.trans Θ).toPartialEquiv q = Θ.toPartialEquiv (Ψ.toPartialEquiv q) := rfl
    rw [hΦq, show Ψ.toPartialEquiv q = _ from hΨ_apply q, ← hiff, hGq, Prod.mk_eq_zero,
      sub_eq_zero, sub_eq_zero,
      (extChartAt 𝓘(ℝ, F) y).injOn.eq_iff k1 k2, (extChartAt 𝓘(ℝ, F) y).injOn.eq_iff k2 k3]

theorem OMA.solution : type_of% @OMA.S_mo_84224.main := @mo84224_main
