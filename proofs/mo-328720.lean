import OMAStatements.S_mo_328720

/- The crux is the following equivalence, with E = Fin 3 → ℂ.
   ∀ (A : E →ₗ[ℂ] E), Module.finrank ℂ A.range ≤ 1 ↔
     ∀ (u v : E) (i j : Fin 3), minor A u v i j = 0 -/

open Set Topology Manifold OMA.S_mo_328720

private theorem rank_le_one_iff_minors (A : E →ₗ[ℂ] E) :
    Module.finrank ℂ A.range ≤ 1 ↔
      ∀ (u v : E) (i j : Fin 3), minor A u v i j = 0 := by
  refine (finrank_le_one_iff (K := ℂ) (V := A.range)).trans ?_
  constructor
  · rintro ⟨w, hw⟩ u v i j
    obtain ⟨a, ha⟩ := hw ⟨A u, LinearMap.mem_range_self A u⟩
    obtain ⟨b, hb⟩ := hw ⟨A v, LinearMap.mem_range_self A v⟩
    have hu : a • (w : E) = A u := congrArg Subtype.val ha
    have hv : b • (w : E) = A v := congrArg Subtype.val hb
    rw [minor, ← hu, ← hv]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    by_cases hp : ∃ (u : E) (i : Fin 3), A u i ≠ 0
    · obtain ⟨u, i, hi⟩ := hp
      refine ⟨⟨A u, LinearMap.mem_range_self A u⟩, ?_⟩
      rintro ⟨_, v, rfl⟩
      refine ⟨A v i / A u i, Subtype.ext ?_⟩
      funext j
      change A v i / A u i * A u j = A v j
      rw [div_mul_eq_mul_div, div_eq_iff hi]
      simpa [mul_comm] using (sub_eq_zero.mp (h u v i j)).symm
    · refine ⟨0, ?_⟩
      rintro ⟨_, v, rfl⟩
      refine ⟨0, Subtype.ext ?_⟩
      funext i
      change ((0 : ℂ) • (0 : E)) i = A v i
      rw [zero_smul, Pi.zero_apply]
      by_contra hi
      exact hp ⟨v, i, Ne.symm hi⟩

private theorem rank_in_charts {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace E N] {f : M → N} {x y : M} (hy : y ∈ locus f) :
    Module.finrank ℂ (inCharts f x y).range ≤ 1 := by
  let Q : E →ₗ[ℂ] E :=
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E (f x)) (f y)).toLinearMap
  calc
    _ ≤ Module.finrank ℂ (Q.comp (D f y)).range :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    _ = Module.finrank ℂ ((D f y).range.map Q) :=
      congrArg (fun S : Submodule ℂ E => Module.finrank ℂ S) (LinearMap.range_comp (D f y) Q)
    _ ≤ _ := (Submodule.finrank_map_le Q _).trans hy

private theorem locus_discrete {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace E N] {f : M → N}
    (ht : ∀ x ∈ locus f, transverse f x) : IsDiscrete (locus f) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨u, v, i, j, L, hL⟩ := ht x hx
  let e := chartAt E x
  let g : E → E := fun z k => minor (inCharts f x (e.symm z)) (u k) (v k) (i k) (j k)
  change HasStrictFDerivAt g (L : E →L[ℂ] E) (e x) at hL
  let p := hL.toOpenPartialHomeomorph g
  have hxe : x ∈ e.source := mem_chart_source E x
  have hxp : e x ∈ p.source := hL.mem_toOpenPartialHomeomorph_source
  have vanishes (y : M) (hye : y ∈ e.source) (hy : y ∈ locus f) : g (e y) = 0 := by
    funext k
    change minor (inCharts f x (e.symm (e y))) (u k) (v k) (i k) (j k) = 0
    rw [e.left_inv hye]
    exact (rank_le_one_iff_minors _).mp (rank_in_charts hy) _ _ _ _
  refine ⟨e.source ∩ e ⁻¹' p.source, e.isOpen_inter_preimage p.open_source, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨hye, hyp⟩, hy⟩
    apply Set.mem_singleton_iff.mpr
    apply e.injOn hye hxe
    apply p.injOn hyp hxp
    change g (e y) = g (e x)
    exact (vanishes y hye hy).trans (vanishes x hxe hx).symm
  · rintro rfl
    exact ⟨⟨hxe, hxp⟩, hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_328720.main := by
  intro M N _ _ _ _ _ f _ hc ht
  have hf : (locus f).Finite := hc.isCompact.finite (locus_discrete ht)
  refine ⟨fun x => rank_le_one_iff_minors (D f x), hf, ?_⟩
  intro t hT1
  letI : TopologicalSpace ↥(locus f) := t
  letI : T1Space ↥(locus f) := hT1
  letI : Finite ↥(locus f) := hf.to_subtype
  letI : DiscreteTopology ↥(locus f) :=
    DiscreteTopology.of_finite_of_isClosed_singleton fun _ => isClosed_singleton
  have hdim := topologicalKrullDim_zero_of_discreteTopology ↥(locus f)
  refine ⟨hdim, ?_⟩
  rintro ⟨x, hx⟩
  let y : ↥(locus f) := ⟨x, hx⟩
  haveI : Nonempty (TopologicalSpace.IrreducibleCloseds ↥(locus f)) :=
    ⟨⟨{y}, isIrreducible_singleton, isClosed_singleton⟩⟩
  exact le_antisymm hdim Order.krullDim_nonneg
