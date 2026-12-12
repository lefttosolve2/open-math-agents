import OMAStatements.S_mo_328720

open OMA.S_mo_328720 Set Filter Topology Manifold

namespace OMA.P_mo_328720

lemma rank_iff_span (A : E →ₗ[ℂ] E) :
    Module.finrank ℂ A.range ≤ 1 ↔ ∃ w : E, A.range ≤ ℂ ∙ w := by
  rw [← rank_submodule_le_one_iff', ← Module.finrank_eq_rank, Nat.cast_le_one]

lemma minor_of_smul {A : E →ₗ[ℂ] E} {u v w : E} {a b : ℂ}
    (hu : a • w = A u) (hv : b • w = A v) (i j : Fin 3) :
    minor A u v i j = 0 := by
  simp only [minor, ← hu, ← hv, Pi.smul_apply, smul_eq_mul]
  ring

lemma rank_iff_minors (A : E →ₗ[ℂ] E) :
    Module.finrank ℂ A.range ≤ 1 ↔ ∀ u v i j, minor A u v i j = 0 := by
  classical
  rw [rank_iff_span]
  constructor
  · rintro ⟨w, hw⟩ u v i j
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hw ⟨u, rfl⟩)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hw ⟨v, rfl⟩)
    exact minor_of_smul ha hb i j
  · intro h
    by_cases hA : ∃ u i, A u i ≠ 0
    · obtain ⟨u, i, hi⟩ := hA
      refine ⟨A u, ?_⟩
      rintro _ ⟨v, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨A v i / A u i, ?_⟩
      ext j
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hi]
      exact (mul_comm _ _).trans (sub_eq_zero.mp (h u v i j)).symm
    · push_neg at hA
      refine ⟨0, ?_⟩
      rintro _ ⟨v, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨0, ?_⟩
      ext j
      simp [hA v j]

lemma rank_comp (P A Q : E →ₗ[ℂ] E) (hA : Module.finrank ℂ A.range ≤ 1) :
    Module.finrank ℂ ((Q.comp A).comp P).range ≤ 1 := by
  obtain ⟨w, hw⟩ := (rank_iff_span A).mp hA
  refine (rank_iff_span _).mpr ⟨Q w, ?_⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hw ⟨P v, rfl⟩)
  exact Submodule.mem_span_singleton.mpr ⟨a, by
    simpa only [LinearMap.comp_apply, map_smul] using congrArg Q ha⟩

end OMA.P_mo_328720

open OMA.P_mo_328720

theorem OMA.solution : type_of% @OMA.S_mo_328720.main := by
  classical
  intro M N _ _ _ _ _ f _ hclosed htrans
  have hn : (locus f).Finite := by
    apply hclosed.isCompact.finite
    apply IsDiscrete.of_nhdsWithin
    intro x hx
    obtain ⟨u, v, i, j, L, hg⟩ := htrans x hx
    let e := chartAt E x
    let g : E → E := fun z k =>
      minor (inCharts f x (e.symm z)) (u k) (v k) (i k) (j k)
    change HasStrictFDerivAt g (L : E →L[ℂ] E) (e x) at hg
    have hxsource : x ∈ e.source := mem_chart_source E x
    have hzero {y : M} (hy : y ∈ e.source) (hyl : y ∈ locus f) : g (e y) = 0 := by
      change (fun k => minor (inCharts f x (e.symm (e y))) (u k) (v k) (i k) (j k)) = 0
      rw [e.left_inv hy]
      funext k
      change minor (inCharts f x y) (u k) (v k) (i k) (j k) = 0
      exact (rank_iff_minors _).mp (rank_comp _ _ _ hyl) _ _ _ _
    have ht : Tendsto e (𝓝 x) (𝓝 (e x)) := e.continuousAt hxsource
    rw [Filter.le_pure_iff]
    change ∀ᶠ y in 𝓝[locus f] x, y = x
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [chart_source_mem_nhds E x, ht.eventually hg.eventually_left_inverse]
      with y hy hinv hyl
    have heq : e y = e x := by
      rw [← hinv, hzero hy hyl, ← hzero hxsource hx, hg.localInverse_apply_image]
    exact (e.left_inv hy).symm.trans ((congrArg e.symm heq).trans (e.left_inv hxsource))
  refine ⟨fun x => rank_iff_minors (D f x), hn, ?_⟩
  intro t ht
  letI : TopologicalSpace ↥(locus f) := t
  letI : T1Space ↥(locus f) := ht
  letI : Finite ↥(locus f) := hn.to_subtype
  have hle := topologicalKrullDim_zero_of_discreteTopology ↥(locus f)
  refine ⟨hle, ?_⟩
  rintro ⟨x, hx⟩
  let z : ↥(locus f) := ⟨x, hx⟩
  letI : Nonempty (TopologicalSpace.IrreducibleCloseds ↥(locus f)) :=
    ⟨⟨{z}, isIrreducible_singleton, isClosed_singleton⟩⟩
  exact le_antisymm hle Order.krullDim_nonneg
