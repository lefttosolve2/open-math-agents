import OMAStatements.S_mo_351859

-- Problem: Extension of semi-flows on a locally compact metric space
-- Upstream: statements/mo-351859.lean (declaration OMA.S_mo_351859.main)
-- Credit: @scott-cmd11 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_351859.Proof

open Set Filter Topology
open scoped NNReal

/-- If a connected set `S` meets an open set `U` and misses `frontier U`, then `S ⊆ U`. -/
private lemma subset_of_isConnected_disjoint_frontier {X : Type*} [TopologicalSpace X]
    {S U : Set X} (hS : IsConnected S) (hU : IsOpen U)
    (hmeet : (S ∩ U).Nonempty) (hdisj : Disjoint S (frontier U)) : S ⊆ U := by
  have hcov : S ⊆ U ∪ (closure U)ᶜ := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · right
      intro hxcl
      have hxfr : x ∈ frontier U := ⟨hxcl, by rwa [hU.interior_eq]⟩
      exact Set.disjoint_left.mp hdisj hx hxfr
  have h1 : (S ∩ (U ∩ (closure U)ᶜ)).Nonempty → False := by
    rintro ⟨x, _, hxU, hxcl⟩
    exact hxcl (subset_closure hxU)
  have hpre := hS.isPreconnected U (closure U)ᶜ hU isClosed_closure.isOpen_compl hcov hmeet
  intro x hx
  by_contra hxU
  have hxcl : x ∈ (closure U)ᶜ := (hcov hx).resolve_left hxU
  exact h1 (hpre ⟨x, hx, hxcl⟩)

theorem main_proof : type_of% @OMA.S_mo_351859.main := by
  intro X _ _ φ huniq
  -- Choose the unique global orbit through each point x
  let b : X → ℝ → X := fun x => Classical.choose (huniq x)
  have hb_spec : ∀ x, OrbitThrough φ x (b x) := fun x => (Classical.choose_spec (huniq x)).1
  have hb_uniq : ∀ x c, OrbitThrough φ x c → c = b x := fun x c hc =>
    (Classical.choose_spec (huniq x)).2 c hc
  -- Basic algebraic identities for ψ(t, x) := b x t
  have hb_zero : ∀ x, b x 0 = x := fun x => (hb_spec x).2.1
  have hb_cont : ∀ x, Continuous (b x) := fun x => (hb_spec x).1
  have hb_fwd : ∀ x (r : ℝ) (s : ℝ≥0), b x (r + (s : ℝ)) = φ s (b x r) := fun x => (hb_spec x).2.2
  have hb_nonneg : ∀ (s : ℝ≥0) (x : X), b x (s : ℝ) = φ s x := fun s x => by
    have := hb_fwd x 0 s
    simpa [hb_zero] using this
  have hb_add : ∀ (t₁ t₂ : ℝ) (x : X), b (b x t₂) t₁ = b x (t₁ + t₂) := by
    intro t₁ t₂ x
    have horb : OrbitThrough φ (b x t₂) (fun r => b x (r + t₂)) := by
      refine ⟨(hb_cont x).comp (continuous_id.add continuous_const), by simp, fun r s => ?_⟩
      have heq : r + (s : ℝ) + t₂ = (r + t₂) + (s : ℝ) := by ring
      dsimp only
      rw [heq, hb_fwd]
    have hEq := hb_uniq (b x t₂) (fun r => b x (r + t₂)) horb
    exact (congrFun hEq t₁).symm
  -- Forward map φ s is injective for every s : ℝ≥0
  have hφ_inj : ∀ (s : ℝ≥0), Function.Injective (φ s) := by
    intro s x y hxy
    have h1 : b (φ s x) (-(s : ℝ)) = x := by
      rw [← hb_nonneg s x, hb_add, neg_add_cancel, hb_zero]
    have h2 : b (φ s y) (-(s : ℝ)) = y := by
      rw [← hb_nonneg s y, hb_add, neg_add_cancel, hb_zero]
    rw [← h1, ← h2, hxy]
  -- Continuity of y ↦ b y (-T) at any x₀ for any T : ℝ≥0
  have hback_cont : ∀ (T : ℝ≥0) (x₀ : X), ContinuousAt (fun y => b y (-(T : ℝ))) x₀ := by
    intro T x₀
    let K₀ : Set X := b x₀ '' Icc (-(T : ℝ)) 0
    have hK₀_comp : IsCompact K₀ := isCompact_Icc.image (hb_cont x₀)
    obtain ⟨K, hK_comp, hK₀_sub⟩ := exists_compact_superset hK₀_comp
    let U : Set X := interior K
    have hU_open : IsOpen U := isOpen_interior
    have hK₀_U : K₀ ⊆ U := hK₀_sub
    have hU_K : U ⊆ K := interior_subset
    have hfr_sub_K : frontier U ⊆ K := by
      intro z hz
      exact hK_comp.isClosed.closure_subset (closure_mono hU_K hz.1)
    have hfr_comp : IsCompact (frontier U) := hK_comp.of_isClosed_subset isClosed_frontier hfr_sub_K
    -- Image of [0, T] × frontier U under φ is compact (hence closed) and avoids x₀
    let I_nn : Set ℝ≥0 := Icc 0 T
    have hI_comp : IsCompact I_nn := isCompact_Icc
    let C : Set X := (fun p : ℝ≥0 × X => φ p.1 p.2) '' (I_nn ×ˢ frontier U)
    have hC_comp : IsCompact C := (hI_comp.prod hfr_comp).image φ.cont'
    have hC_closed : IsClosed C := hC_comp.isClosed
    have hx₀_not_C : x₀ ∉ C := by
      rintro ⟨⟨s, z⟩, ⟨hsI, hzfr⟩, hsz⟩
      have hz_eq : z = b x₀ (-(s : ℝ)) := by
        have h1 : b (φ s z) (-(s : ℝ)) = z := by
          rw [← hb_nonneg s z, hb_add, neg_add_cancel, hb_zero]
        dsimp only at hsz
        rw [← h1, hsz]
      have hs_mem : -(s : ℝ) ∈ Icc (-(T : ℝ)) 0 := by
        have hs1 : (s : ℝ) ≤ (T : ℝ) := hsI.2
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
        exact ⟨by linarith, by linarith⟩
      have hzU : z ∈ U := hK₀_U ⟨-(s : ℝ), hs_mem, hz_eq.symm⟩
      exact hzfr.2 (by rwa [hU_open.interior_eq])
    -- Open neighborhood W = U ∩ Cᶜ of x₀
    let W : Set X := U ∩ Cᶜ
    have hW_open : IsOpen W := hU_open.inter hC_closed.isOpen_compl
    have hx₀_W : x₀ ∈ W := by
      refine ⟨hK₀_U ⟨0, ⟨by linarith [T.coe_nonneg], le_rfl⟩, hb_zero x₀⟩, hx₀_not_C⟩
    -- For every y ∈ W, b y '' [-T, 0] ⊆ U ⊆ K
    have hW_maps_K : ∀ y ∈ W, b y (-(T : ℝ)) ∈ K := by
      intro y hyW
      have hconn : IsConnected (b y '' Icc (-(T : ℝ)) 0) :=
        (isConnected_Icc (by linarith [T.coe_nonneg])).image _ (hb_cont y).continuousOn
      have hmeet : ((b y '' Icc (-(T : ℝ)) 0) ∩ U).Nonempty :=
        ⟨y, ⟨0, ⟨by linarith [T.coe_nonneg], le_rfl⟩, hb_zero y⟩, hyW.1⟩
      have hdisj : Disjoint (b y '' Icc (-(T : ℝ)) 0) (frontier U) := by
        rw [Set.disjoint_left]
        rintro z ⟨r, hrI, rfl⟩ hzfr
        let s : ℝ≥0 := ⟨-r, by linarith [hrI.2]⟩
        have hsI : s ∈ I_nn := ⟨bot_le, show (-r : ℝ) ≤ (T : ℝ) by linarith [hrI.1]⟩
        have hφ_eq : φ s (b y r) = y := by
          rw [← hb_fwd y r s]
          have : r + (s : ℝ) = 0 := by change r + (-r) = 0; ring
          rw [this, hb_zero]
        exact hyW.2 ⟨(s, b y r), ⟨hsI, hzfr⟩, hφ_eq⟩
      have hsub := subset_of_isConnected_disjoint_frontier hconn hU_open hmeet hdisj
      exact hU_K (hsub ⟨-(T : ℝ), ⟨le_rfl, by linarith [T.coe_nonneg]⟩, rfl⟩)
    -- Now prove Tendsto (fun y => b y (-T)) (𝓝 x₀) (𝓝 (b x₀ (-T))) using compactness of K
    rw [ContinuousAt, tendsto_nhds]
    intro V hVopen hfx₀V
    by_contra hnot
    -- The filter F = map (fun y => b y (-T)) (𝓝 x₀) ⊓ 𝓟 Vᶜ is NeBot and ≤ 𝓟 (K ∩ Vᶜ)
    let f : X → X := fun y => b y (-(T : ℝ))
    let F : Filter X := Filter.map f (𝓝 x₀) ⊓ 𝓟 Vᶜ
    have hF_neBot : F.NeBot := by
      rw [Filter.inf_principal_neBot_iff]
      intro A hA
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hsub : A ⊆ V := fun z hz => by
        by_contra hzV
        have : z ∈ A ∩ Vᶜ := ⟨hz, hzV⟩
        rw [hdisj] at this
        exact this
      exact hnot (Filter.mem_of_superset hA (fun y hy => hsub hy))
    have hF_K : F ≤ 𝓟 (K ∩ Vᶜ) := by
      rw [Filter.le_principal_iff]
      refine Filter.inter_mem ?_ ?_
      · exact Filter.mem_inf_of_left
          (Filter.mem_map.mpr (Filter.mem_of_superset (hW_open.mem_nhds hx₀_W) hW_maps_K))
      · exact Filter.mem_inf_of_right (Filter.mem_principal_self Vᶜ)
    have hKV_comp : IsCompact (K ∩ Vᶜ) := hK_comp.inter_right hVopen.isClosed_compl
    obtain ⟨w, hwKV, hwCl⟩ := hKV_comp.exists_clusterPt hF_K
    -- w is a cluster point of map f (𝓝 x₀)
    have hwMap : MapClusterPt w (𝓝 x₀) f := hwCl.mono inf_le_left
    -- By continuity of φ T, φ T w is a cluster point of map (φ T ∘ f) (𝓝 x₀) = 𝓝 x₀
    have hφT_cont : Continuous (fun z => φ T z) :=
      φ.cont'.comp (continuous_const.prodMk continuous_id)
    have hφw_cl : ClusterPt (φ T w) (Filter.map (fun y => φ T (f y)) (𝓝 x₀)) := by
      have h1 : ClusterPt (φ T w) (Filter.map (fun z => φ T z) (Filter.map f (𝓝 x₀))) :=
        hwMap.map hφT_cont.continuousAt Filter.tendsto_map
      rwa [Filter.map_map] at h1
    have hcomp_id : (fun y => φ T (f y)) = id := by
      funext y
      simp only [f, id_eq, ← hb_fwd y (-(T : ℝ)) T, neg_add_cancel, hb_zero]
    rw [hcomp_id, Filter.map_id] at hφw_cl
    have hφw_eq : φ T w = x₀ := eq_of_nhds_neBot hφw_cl
    have hφfx₀ : φ T (f x₀) = x₀ := congrFun hcomp_id x₀
    have hw_eq : w = f x₀ := hφ_inj T (hφw_eq.trans hφfx₀.symm)
    exact hwKV.2 (hw_eq ▸ hfx₀V)
  -- Joint continuity of (t, x) ↦ b x t at every (t₀, x₀)
  have hjoint : Continuous (fun p : ℝ × X => b p.2 p.1) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    let T : ℝ≥0 := ⟨|t₀| + 1, by positivity⟩
    have ht₀_gt : -(T : ℝ) < t₀ := by
      have : -|t₀| ≤ t₀ := neg_abs_le t₀
      change -(|t₀| + 1) < t₀
      linarith
    -- On the open neighborhood Ioi (-T) ×ˢ univ of (t₀, x₀),
    -- b y t = φ ⟨t + T, _⟩ (b y (-T)), which is continuous!
    let g : ℝ × X → X := fun p => φ ⟨max (p.1 + (T : ℝ)) 0, le_max_right _ _⟩ (b p.2 (-(T : ℝ)))
    have hg_cont : ContinuousAt g (t₀, x₀) := by
      have h1 : ContinuousAt (fun p : ℝ × X => (⟨max (p.1 + (T : ℝ)) 0, le_max_right _ _⟩ : ℝ≥0))
          (t₀, x₀) := by
        refine Continuous.continuousAt ?_
        exact Continuous.subtype_mk ((continuous_fst.add continuous_const).max continuous_const) _
      have h2 : ContinuousAt (fun p : ℝ × X => b p.2 (-(T : ℝ))) (t₀, x₀) :=
        ContinuousAt.comp (g := fun y => b y (-(T : ℝ))) (f := Prod.snd)
          (hback_cont T x₀) continuous_snd.continuousAt
      exact (φ.cont'.continuousAt).comp (h1.prodMk h2)
    refine hg_cont.congr ?_
    have hnhds : Ioi (-(T : ℝ)) ×ˢ (univ : Set X) ∈ 𝓝 (t₀, x₀) :=
      (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀_gt, trivial⟩
    filter_upwards [hnhds] with ⟨t, y⟩ ⟨ht, _⟩
    have ht' : -(T : ℝ) < t := ht
    have hnn : 0 ≤ t + (T : ℝ) := by linarith
    have hmax : max (t + (T : ℝ)) 0 = t + (T : ℝ) := max_eq_left hnn
    let s : ℝ≥0 := ⟨max (t + (T : ℝ)) 0, le_max_right _ _⟩
    change φ s (b y (-(T : ℝ))) = b y t
    rw [← hb_fwd y (-(T : ℝ)) s]
    congr 1
    change -(T : ℝ) + max (t + (T : ℝ)) 0 = t
    rw [hmax]
    ring
  -- Construct the Flow ℝ X
  refine ⟨{ toFun := fun t x => b x t
            cont' := hjoint
            map_add' := fun t₁ t₂ x => (hb_add t₁ t₂ x).symm
            map_zero' := hb_zero }, hb_nonneg⟩

end OMA.S_mo_351859.Proof

theorem OMA.solution : type_of% @OMA.S_mo_351859.main :=
  OMA.S_mo_351859.Proof.main_proof
