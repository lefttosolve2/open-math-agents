import OMAStatements.S_mo_124610

/-!
# Proof of the isometric closure characterization (`mo-124610`)

For an injective continuous linear map `f : H →L[𝕜] X` from a complete inner product
space `H` into a topological vector space `X`:
* `(←)` If `f` is a topological embedding with closed image, then `F = closure (range f)`
  equals `range f`, so `g : H → F` is a bijection and a homeomorphism, and transporting the
  metric of `H` along `g` yields a metric space on `F` inducing the subspace topology and
  making `g` an isometry.
* `(→)` If `F` carries a metric `d` inducing its subspace topology and making `g` an
  isometry, then `f = Subtype.val ∘ g` is a composition of topological embeddings, while
  completeness of `H` and density of `range g` in `F` force `range g = univ`, hence
  `range f = closure (range f)` is closed.
-/

open Set Topology

namespace OMA.P_mo_124610

private lemma inducing_isOpen_iff {α β : Type*} [TopologicalSpace α]
    (tβ : TopologicalSpace β) {g : α → β} (hg_ind : @IsInducing α β _ tβ g)
    (hg_surj : Function.Surjective g) (U : Set β) :
    @IsOpen β tβ U ↔ IsOpen (g ⁻¹' U) := by
  let _ := tβ
  constructor
  · intro hU
    exact hg_ind.continuous.isOpen_preimage U hU
  · intro hpre
    rw [hg_ind.isOpen_iff] at hpre
    rcases hpre with ⟨V, hV, hVeq⟩
    have hVU : V = U := Set.preimage_injective.mpr hg_surj hVeq
    rwa [← hVU]

private lemma eq_top_of_surj_inducing {α β : Type*} [TopologicalSpace α]
    (t₁ t₂ : TopologicalSpace β) {g : α → β} (hg_surj : Function.Surjective g)
    (hg₁ : @IsInducing α β _ t₁ g) (hg₂ : @IsInducing α β _ t₂ g) : t₁ = t₂ := by
  apply TopologicalSpace.ext
  ext U
  rw [inducing_isOpen_iff t₁ hg₁ hg_surj U, inducing_isOpen_iff t₂ hg₂ hg_surj U]

private lemma isometry_closed_range {H F : Type*} [MetricSpace H] [CompleteSpace H]
    [MetricSpace F] {g : H → F} (hg_isom : Isometry g) : IsClosed (range g) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  have hseq : ∀ n : ℕ, ∃ x : H, dist y (g x) < 1 / ((n : ℝ) + 1) := by
    intro n
    rcases Metric.mem_closure_iff.mp hy (1 / ((n : ℝ) + 1)) (by positivity) with
      ⟨z, hz, hdist⟩
    rcases hz with ⟨x, rfl⟩
    exact ⟨x, hdist⟩
  choose u hu using hseq
  have hu_tendsto : Filter.Tendsto (fun n => g (u n)) Filter.atTop (nhds y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm]
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    exact (hu n).trans (hle.trans_lt hN)
  have hgu_cauchy : CauchySeq (fun n => g (u n)) := hu_tendsto.cauchySeq
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff] at hgu_cauchy ⊢
    intro ε hε
    rcases hgu_cauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    simpa only [hg_isom.dist_eq] using hN m hm n hn
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hgx_tendsto : Filter.Tendsto (fun n => g (u n)) Filter.atTop (nhds (g x)) :=
    hg_isom.continuous.continuousAt.tendsto.comp hx
  have hy_eq : y = g x := tendsto_nhds_unique hu_tendsto hgx_tendsto
  exact ⟨x, hy_eq.symm⟩

private lemma solve_main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (H X : Type)
      [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
      [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
      [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
      (f : H →L[𝕜] X) (_ : Function.Injective f),
      let F := ↥(closure (range f))
      let g : H → F := fun x => ⟨f x, subset_closure ⟨x, rfl⟩⟩
      (∃ d : MetricSpace F,
        letI := d
        d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = TopologicalSpace.induced Subtype.val
          (inferInstance : TopologicalSpace X) ∧ Isometry g) ↔
        IsEmbedding f ∧ IsClosed (range f) := by
  intro 𝕜 _ H X _ _ _ _ _ tX _ _ f hf_inj F g
  constructor
  · rintro ⟨d, htop, hg_isom⟩
    have hg_emb_d : @IsEmbedding H F _ d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace g :=
      @Isometry.isEmbedding H F _ d.toPseudoMetricSpace.toPseudoEMetricSpace g hg_isom
    have hg_emb_F : IsEmbedding g := by
      convert hg_emb_d using 1
      exact htop.symm
    have hf_emb : IsEmbedding f := IsEmbedding.subtypeVal.comp hg_emb_F
    have hg_closed_d : @IsClosed F d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (range g) :=
      @isometry_closed_range H F _ _ d g hg_isom
    have hg_closed_F : IsClosed (range g) := by
      convert hg_closed_d using 1
      exact htop.symm
    have hg_dense : closure (range g) = Set.univ := by
      rw [eq_univ_iff_forall]
      intro y
      rw [mem_closure_iff]
      intro U hU hyU
      rw [isOpen_induced_iff] at hU
      rcases hU with ⟨V, hV, rfl⟩
      rcases mem_closure_iff.mp y.2 V hV hyU with ⟨z, hzV, x, rfl⟩
      exact ⟨g x, hzV, x, rfl⟩
    have hg_range : range g = Set.univ := by
      rw [← hg_closed_F.closure_eq, hg_dense]
    have hf_closed : IsClosed (range f) := by
      rw [← closure_subset_iff_isClosed]
      intro y hy
      have hyF : (⟨y, hy⟩ : F) ∈ range g := by
        rw [hg_range]
        trivial
      rcases hyF with ⟨x, hx⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    exact ⟨hf_emb, hf_closed⟩
  · rintro ⟨hf_emb, hf_closed⟩
    have hg_inj : Function.Injective g := fun x₁ x₂ h =>
      hf_inj (congrArg Subtype.val h)
    have hg_surj : Function.Surjective g := by
      intro ⟨y, hy⟩
      rw [hf_closed.closure_eq] at hy
      rcases hy with ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    have hg_bij : Function.Bijective g := ⟨hg_inj, hg_surj⟩
    let e : H ≃ F := Equiv.ofBijective g hg_bij
    let d : MetricSpace F := MetricSpace.induced e.symm e.symm.injective inferInstance
    have hg_isom : @Isometry H F _ d.toPseudoMetricSpace.toPseudoEMetricSpace g := by
      intro x₁ x₂
      change edist (e.symm (g x₁)) (e.symm (g x₂)) = edist x₁ x₂
      have hx₁ : e.symm (g x₁) = x₁ := e.left_inv x₁
      have hx₂ : e.symm (g x₂) = x₂ := e.left_inv x₂
      rw [hx₁, hx₂]
    have hg_ind_d : @IsInducing H F _ d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace g := by
      rcases @Isometry.isEmbedding H F _ d.toPseudoMetricSpace.toPseudoEMetricSpace g hg_isom with
        ⟨h, _⟩
      exact h
    have hg_ind_F : IsInducing g := by
      refine ⟨?_⟩
      apply TopologicalSpace.ext
      ext U
      simp only [isOpen_induced_iff]
      have hf_ind : @IsOpen H (TopologicalSpace.induced f tX) U ↔ IsOpen U := by
        rw [← hf_emb.eq_induced]
      rw [← hf_ind, isOpen_induced_iff]
      constructor
      · rintro ⟨W, hW, rfl⟩
        exact ⟨Subtype.val ⁻¹' W, ⟨W, hW, rfl⟩, rfl⟩
      · rintro ⟨V, ⟨W, hW, rfl⟩, rfl⟩
        exact ⟨W, hW, rfl⟩
    refine ⟨d, ?_, hg_isom⟩
    exact eq_top_of_surj_inducing d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (TopologicalSpace.induced Subtype.val tX) hg_surj hg_ind_d hg_ind_F

end OMA.P_mo_124610

theorem OMA.solution : type_of% @OMA.S_mo_124610.main :=
  OMA.P_mo_124610.solve_main
