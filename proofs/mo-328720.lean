import OMAStatements.S_mo_328720
import Mathlib

-- Problem: mo-328720
-- Upstream: https://mathoverflow.net/questions/328720
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Set Filter Topology Manifold


namespace OMA.Aux_mo_328720

open OMA.S_mo_328720

theorem rank_le_one_iff_minors (A : E →ₗ[ℂ] E) :
    Module.finrank ℂ A.range ≤ 1 ↔ ∀ u v i j, minor A u v i j = 0 := by
  constructor
  · intro h u v i j
    obtain ⟨g, hg⟩ := finrank_le_one_iff.mp h
    obtain ⟨a, ha⟩ := hg ⟨A u, ⟨u, rfl⟩⟩
    obtain ⟨b, hb⟩ := hg ⟨A v, ⟨v, rfl⟩⟩
    have hu : a • (g : E) = A u := congrArg Subtype.val ha
    have hv : b • (g : E) = A v := congrArg Subtype.val hb
    rw [minor, ← hu, ← hv]
    change (a * g.val i) * (b * g.val j) - (a * g.val j) * (b * g.val i) = 0
    ring
  · intro h
    by_cases hz : ∀ u, A u = 0
    · refine finrank_le_one (0 : A.range) ?_
      rintro ⟨w, v, rfl⟩
      exact ⟨0, Subtype.ext (by simpa only [zero_smul, Submodule.coe_zero] using (hz v).symm)⟩
    · push Not at hz
      obtain ⟨u, hu⟩ := hz
      have hi : ∃ i, A u i ≠ 0 := by
        by_contra! hn
        exact hu (funext hn)
      obtain ⟨i, hi⟩ := hi
      refine finrank_le_one (⟨A u, u, rfl⟩ : A.range) ?_
      rintro ⟨w, v, rfl⟩
      refine ⟨A v i / A u i, Subtype.ext (funext fun j => ?_)⟩
      change A v i / A u i * A u j = A v j
      rw [div_mul_eq_mul_div, div_eq_iff hi]
      have hminor : A u i * A v j - A u j * A v i = 0 := h u v i j
      linear_combination -hminor

theorem rank_inCharts_le {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace E N] (f : M → N) (x y : M) (hy : y ∈ locus f) :
    Module.finrank ℂ (inCharts f x y).range ≤ 1 := by
  let e := chartAt E x
  let d := chartAt E (f x)
  let P : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (e y)).toLinearMap
  let Q : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) d (f y)).toLinearMap
  change Module.finrank ℂ ((Q.comp (D f y)).comp P).range ≤ 1
  refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
  rw [LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans hy

theorem discrete_locus {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace E N] (f : M → N)
    (ht : ∀ x ∈ locus f, transverse f x) : IsDiscrete (locus f) := by
  apply isDiscrete_iff_nhdsWithin.mpr
  intro x hx
  obtain ⟨u, v, i, j, L, hL⟩ := ht x hx
  let e := chartAt E x
  let F : E → E := fun z k => minor (inCharts f x (e.symm z)) (u k) (v k) (i k) (j k)
  change HasStrictFDerivAt F (L : E →L[ℂ] E) (e x) at hL
  have he : x ∈ e.source := mem_chart_source E x
  have hzero (y : M) (hs : y ∈ e.source) (hy : y ∈ locus f) : F (e y) = 0 := by
    funext k
    change minor (inCharts f x (e.symm (e y))) (u k) (v k) (i k) (j k) = 0
    rw [e.left_inv hs]
    exact (rank_le_one_iff_minors _).mp (rank_inCharts_le f x y hy) _ _ _ _
  have hinv : ∀ᶠ y in 𝓝 x, hL.localInverse F L (e x) (F (e y)) = e y :=
    (e.continuousAt he).tendsto.eventually hL.eventually_left_inverse
  refine le_antisymm (le_pure_iff.mpr ?_) (pure_le_nhdsWithin hx)
  change ∀ᶠ y in 𝓝[locus f] x, y ∈ ({x} : Set M)
  filter_upwards [hinv.filter_mono nhdsWithin_le_nhds,
    (nhdsWithin_le_nhds (chart_source_mem_nhds E x) : e.source ∈ 𝓝[locus f] x),
    self_mem_nhdsWithin] with y hiy hsy hy
  have hxy : F (e y) = F (e x) := (hzero y hsy hy).trans (hzero x he hx).symm
  rw [hxy, hL.localInverse_apply_image] at hiy
  exact Set.mem_singleton_iff.mpr (e.injOn hsy he hiy.symm)

end OMA.Aux_mo_328720

theorem OMA.solution : type_of% @OMA.S_mo_328720.main := by
  open OMA.S_mo_328720 OMA.Aux_mo_328720 in
  intro M N _ _ _ _ _ f _ hc ht
  have hf : (locus f).Finite := hc.isCompact.finite (discrete_locus f ht)
  refine ⟨fun x => rank_le_one_iff_minors (D f x), hf, ?_⟩
  intro t ht1
  let : TopologicalSpace ↥(locus f) := t
  let : T1Space ↥(locus f) := ht1
  let : Finite ↥(locus f) := hf.to_subtype
  have hd := topologicalKrullDim_zero_of_discreteTopology ↥(locus f)
  refine ⟨hd, ?_⟩
  rintro ⟨x, hx⟩
  refine le_antisymm hd (Order.krullDim_nonneg_iff.mpr ?_)
  exact ⟨⟨{⟨x, hx⟩}, isIrreducible_singleton, isClosed_singleton⟩⟩
