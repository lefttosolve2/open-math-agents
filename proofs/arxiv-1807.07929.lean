import OMAStatements.S_arxiv_1807_07929

namespace OMA.P_arxiv_1807_07929

open OMA.S_arxiv_1807_07929 Filter Topology

theorem solution : type_of% @OMA.S_arxiv_1807_07929.main := by
  intro G _ _ _ _ _ Γ _ _ u
  -- Step 1: Find a compact set K ⊆ G such that K * Γ = G (every g ∈ G is k * γ with k ∈ K, γ ∈ Γ)!
  have hcov : ∃ K : Set G, IsCompact K ∧ ∀ g : G, ∃ k ∈ K, ∃ γ : Γ, g = k * (γ : G) := by
    let π : G → G ⧸ Γ := QuotientGroup.mk
    have hπ_open : IsOpenMap π := QuotientGroup.isOpenMap_coe
    have hπ_cont : Continuous π := continuous_quot_mk
    -- For each x : G, pick a compact neighborhood V x of x
    have hex : ∀ x : G, ∃ U : Set G, IsOpen U ∧ x ∈ U ∧ IsCompact (closure U) := fun x => by
      obtain ⟨V, hVcomp, hVx⟩ := exists_compact_mem_nhds x
      obtain ⟨U, hUV, hUopen, hxU⟩ := mem_nhds_iff.mp hVx
      exact ⟨U, hUopen, hxU, hVcomp.of_isClosed_subset isClosed_closure
        (closure_minimal hUV hVcomp.isClosed)⟩
    choose U hU_open hU_mem hU_comp using hex
    obtain ⟨F, hF_cov⟩ := (isCompact_univ (X := G ⧸ Γ)).elim_finite_subcover
      (fun x : G => π '' U x)
      (fun x => hπ_open _ (hU_open x))
      (fun q _ => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        exact Set.mem_iUnion.mpr ⟨x, x, hU_mem x, rfl⟩)
    let K : Set G := ⋃ x ∈ F, closure (U x)
    have hK_comp : IsCompact K := F.isCompact_biUnion fun x _ => hU_comp x
    refine ⟨K, hK_comp, fun g => ?_⟩
    have hmem : π g ∈ ⋃ x ∈ F, π '' U x := hF_cov (Set.mem_univ _)
    simp only [Set.mem_iUnion, Set.mem_image] at hmem
    obtain ⟨x, hxF, k, hkU, hkg⟩ := hmem
    have hrel : k⁻¹ * g ∈ Γ := QuotientGroup.eq.mp hkg
    refine ⟨k, Set.mem_biUnion hxF (subset_closure hkU), ⟨k⁻¹ * g, hrel⟩, by group⟩
  obtain ⟨K, hK_comp, hK_cov⟩ := hcov
  -- Step 2: Γ is discrete in T2 topological group G, hence closed!
  have hΓ_closed : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete (H := Γ)
  -- Step 3: Show conjugatesOf (u : G) is closed via closure_subset_iff_isClosed!
  rw [← closure_subset_iff_isClosed]
  intro x hx
  -- Let f(g) = g * u * g⁻¹; we have x ∈ closure (range f) = closure (f '' (K * Γ))
  -- Use clusterPt on K × (conjugatesOf_Γ u)!
  -- Even simpler: by mem_closure_iff_clusterPt, there is a filter ℱ ≤ 𝓟 (conjugatesOf u) with ℱ ≤ 𝓝 x, ℱ.NeBot
  rw [mem_closure_iff_clusterPt] at hx
  let ℱ := 𝓝 x ⊓ 𝓟 (conjugatesOf (u : G))
  have hℱ_ne : ℱ.NeBot := hx
  -- For each y ∈ conjugatesOf (u : G), pick k y ∈ K and γ y : Γ with y = (k y * γ y) * u * (k y * γ y)⁻¹
  have hrep : ∀ y : G, y ∈ conjugatesOf (u : G) →
      ∃ k ∈ K, ∃ γ : Γ, y = k * ((γ : G) * (u : G) * (γ : G)⁻¹) * k⁻¹ := by
    intro y hy
    obtain ⟨g, hg⟩ := hy
    have hy_eq : y = (g : G) * (u : G) * (g : G)⁻¹ := eq_mul_inv_of_mul_eq hg.symm
    obtain ⟨k, hkK, γ, hkγ⟩ := hK_cov (g : G)
    refine ⟨k, hkK, γ, ?_⟩
    rw [hy_eq, hkγ]
    group
  classical
  let pickK : G → G := fun y =>
    if h : y ∈ conjugatesOf (u : G) then (hrep y h).choose else 1
  let pickΓ : G → Γ := fun y =>
    if h : y ∈ conjugatesOf (u : G) then (hrep y h).choose_spec.2.choose else 1
  have hpickK_mem : ∀ y ∈ conjugatesOf (u : G), pickK y ∈ K := fun y hy => by
    simp only [pickK, dif_pos hy]
    exact (hrep y hy).choose_spec.1
  have hpick_eq : ∀ y ∈ conjugatesOf (u : G),
      y = pickK y * ((pickΓ y : G) * (u : G) * (pickΓ y : G)⁻¹) * (pickK y)⁻¹ := fun y hy => by
    simp only [pickK, pickΓ, dif_pos hy]
    exact (hrep y hy).choose_spec.2.choose_spec
  -- Since K is compact and pickK maps ℱ into K, there is a cluster point k₀ ∈ K of Filter.map pickK ℱ!
  have hmap_le : Filter.map pickK ℱ ≤ 𝓟 K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.mem_inf_of_right (fun y hy => hpickK_mem y hy)
  obtain ⟨k₀, hk₀K, hk₀_cl⟩ := hK_comp hmap_le
  -- Now consider the filter 𝒢 = ℱ ⊓ comap pickK (𝓝 k₀) (which is NeBot since ClusterPt k₀ (map pickK ℱ)!)
  let 𝒢 := ℱ ⊓ Filter.comap pickK (𝓝 k₀)
  have h𝒢_ne : 𝒢.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hmap : Filter.map pickK 𝒢 = ⊥ := by rw [hbot, Filter.map_bot]
    have hpp : Filter.map pickK 𝒢 = Filter.map pickK ℱ ⊓ 𝓝 k₀ := Filter.push_pull pickK ℱ (𝓝 k₀)
    rw [hpp, inf_comm] at hmap
    exact hk₀_cl.ne hmap
  -- Along 𝒢: id → x and pickK → k₀, so (pickK y)⁻¹ * y * (pickK y) → k₀⁻¹ * x * k₀!
  have hid_lim : Tendsto id 𝒢 (𝓝 x) :=
    tendsto_id.mono_left (inf_le_left.trans inf_le_left)
  have hK_lim : Tendsto pickK 𝒢 (𝓝 k₀) :=
    tendsto_comap.mono_left inf_le_right
  have hconj_lim : Tendsto (fun y => (pickK y)⁻¹ * y * pickK y) 𝒢 (𝓝 (k₀⁻¹ * x * k₀)) :=
    ((hK_lim.inv.mul hid_lim).mul hK_lim)
  -- For y ∈ conjugatesOf u (which is in 𝒢!), (pickK y)⁻¹ * y * pickK y = γ * u * γ⁻¹ ∈ Γ!
  have hmem_ev : ∀ᶠ y in 𝒢, (pickK y)⁻¹ * y * pickK y = (pickΓ y : G) * (u : G) * (pickΓ y : G)⁻¹ := by
    filter_upwards [Filter.mem_inf_of_left (Filter.mem_inf_of_right (Set.Subset.refl _))] with y hy
    have heq := hpick_eq y hy
    calc (pickK y)⁻¹ * y * pickK y
        = (pickK y)⁻¹ * (pickK y * ((pickΓ y : G) * (u : G) * (pickΓ y : G)⁻¹) * (pickK y)⁻¹) * pickK y := by rw [← heq]
      _ = (pickΓ y : G) * (u : G) * (pickΓ y : G)⁻¹ := by group
  -- Hence k₀⁻¹ * x * k₀ ∈ closure (Γ : Set G) = Γ!
  have hlimit_in_Γ : k₀⁻¹ * x * k₀ ∈ (Γ : Set G) := by
    rw [← hΓ_closed.closure_eq, mem_closure_iff_clusterPt]
    have hcl : ClusterPt (k₀⁻¹ * x * k₀) (Filter.map (fun y => (pickK y)⁻¹ * y * pickK y) 𝒢) :=
      ClusterPt.of_le_nhds hconj_lim
    refine hcl.mono (Filter.le_principal_iff.mpr ?_)
    rw [Filter.mem_map]
    filter_upwards [hmem_ev] with y hy
    change (pickK y)⁻¹ * y * pickK y ∈ (Γ : Set G)
    rw [hy]
    exact Γ.mul_mem (Γ.mul_mem (pickΓ y).2 u.2) (Γ.inv_mem (pickΓ y).2)
  -- Since Γ has DiscreteTopology, {⟨k₀⁻¹ * x * k₀, hlimit_in_Γ⟩} is open in Γ,
  -- so there is an open set W in G with W ∩ Γ = {k₀⁻¹ * x * k₀}!
  have hopen_sing : IsOpen ({⟨k₀⁻¹ * x * k₀, hlimit_in_Γ⟩} : Set Γ) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen_sing
  obtain ⟨W, hW_open, hW_eq⟩ := hopen_sing
  have hW_mem : k₀⁻¹ * x * k₀ ∈ W := by
    have : (⟨k₀⁻¹ * x * k₀, hlimit_in_Γ⟩ : Γ) ∈ Subtype.val ⁻¹' W := by rw [hW_eq]; rfl
    exact this
  have hW_ev : ∀ᶠ y in 𝒢, (pickK y)⁻¹ * y * pickK y ∈ W :=
    hconj_lim.eventually (hW_open.mem_nhds hW_mem)
  obtain ⟨y, hy_eq, hy_W⟩ := (hmem_ev.and hW_ev).exists
  have hγu_mem : (⟨(pickΓ y : G) * (u : G) * (pickΓ y : G)⁻¹,
      Γ.mul_mem (Γ.mul_mem (pickΓ y).2 u.2) (Γ.inv_mem (pickΓ y).2)⟩ : Γ) ∈ Subtype.val ⁻¹' W := by
    change (pickΓ y : G) * (u : G) * (pickΓ y : G)⁻¹ ∈ W
    rwa [← hy_eq]
  rw [hW_eq, Set.mem_singleton_iff] at hγu_mem
  have hval_eq : (pickΓ y : G) * (u : G) * (pickΓ y : G)⁻¹ = k₀⁻¹ * x * k₀ :=
    congrArg Subtype.val hγu_mem
  refine ⟨Units.mk (k₀ * (pickΓ y : G)) (k₀ * (pickΓ y : G))⁻¹ (mul_inv_cancel _) (inv_mul_cancel _), ?_⟩
  change (k₀ * (pickΓ y : G)) * (u : G) = x * (k₀ * (pickΓ y : G))
  have hconj_eq : (k₀ * (pickΓ y : G)) * (u : G) * (k₀ * (pickΓ y : G))⁻¹ = x := by
    calc (k₀ * (pickΓ y : G)) * (u : G) * (k₀ * (pickΓ y : G))⁻¹
        = k₀ * ((pickΓ y : G) * (u : G) * (pickΓ y : G)⁻¹) * k₀⁻¹ := by group
      _ = k₀ * (k₀⁻¹ * x * k₀) * k₀⁻¹ := by rw [hval_eq]
      _ = x := by group
  rw [← hconj_eq]
  group

end OMA.P_arxiv_1807_07929

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_07929.main :=
  OMA.P_arxiv_1807_07929.solution
