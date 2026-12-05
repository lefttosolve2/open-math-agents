import OMAStatements.S_mo_262185
import Mathlib

open scoped Pointwise Topology

theorem OMA.solution : type_of% @OMA.S_mo_262185.main := by
  intro d e B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ ψ hψ hsurj
  have hcont : Continuous ψ := hψ.continuous
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) B
  have : LocallyCompactSpace C := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin e)) C
  have : LocallyConnectedSpace B :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) B
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : B)
  have hScomp : IsCompact (K ∪ K⁻¹) := hK.union hK.inv
  have hSinv : (K ∪ K⁻¹)⁻¹ = K ∪ K⁻¹ := by rw [Set.union_inv, inv_inv, Set.union_comm]
  have hSnhds : K ∪ K⁻¹ ∈ 𝓝 (1 : B) := Filter.mem_of_superset hK1 Set.subset_union_left
  have hpow : ∀ n : ℕ, IsCompact ((K ∪ K⁻¹) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact ih.mul hScomp
  have hTopen : IsOpen (⋃ n : ℕ, (K ∪ K⁻¹) ^ n) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    refine Filter.mem_of_superset (singleton_mul_mem_nhds_of_nhds_one x hSnhds) ?_
    intro y hy
    obtain ⟨a, ha, s, hs, rfl⟩ := Set.mem_mul.mp hy
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact Set.mem_iUnion.mpr ⟨n + 1, by rw [pow_succ]; exact Set.mul_mem_mul hn hs⟩
  have hTclosed : IsClosed (⋃ n : ℕ, (K ∪ K⁻¹) ^ n) := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨y, hy1, hy2⟩ :=
      mem_closure_iff_nhds.mp hx _ (singleton_mul_mem_nhds_of_nhds_one x hSnhds)
    obtain ⟨a, ha, s, hs, rfl⟩ := Set.mem_mul.mp hy1
    rw [Set.mem_singleton_iff] at ha
    subst ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy2
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [pow_succ]
    have h1 : s⁻¹ ∈ K ∪ K⁻¹ := by rw [← hSinv]; exact Set.inv_mem_inv.mpr hs
    have h2 := Set.mul_mem_mul hn h1
    simpa using h2
  have h1T : (1 : B) ∈ ⋃ n : ℕ, (K ∪ K⁻¹) ^ n := Set.mem_iUnion.mpr ⟨0, by simp⟩
  have hsubT : connectedComponent (1 : B) ⊆ ⋃ n : ℕ, (K ∪ K⁻¹) ^ n :=
    IsClopen.connectedComponent_subset ⟨hTclosed, hTopen⟩ h1T
  have hσ0 : IsSigmaCompact (connectedComponent (1 : B)) :=
    (isSigmaCompact_iUnion_of_isCompact _ hpow).of_isClosed_subset
      isClosed_connectedComponent hsubT
  have : SigmaCompactSpace B := by
    rw [← isSigmaCompact_univ_iff]
    have hu : (Set.univ : Set B) = ⋃ q : B ⧸ Subgroup.connectedComponentOfOne B,
        (fun x => q.out * x) '' connectedComponent (1 : B) := by
      symm
      rw [Set.eq_univ_iff_forall]
      intro b
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.connectedComponentOfOne B) b
      refine Set.mem_iUnion.mpr ⟨(b : B ⧸ Subgroup.connectedComponentOfOne B), (h : B)⁻¹, ?_, ?_⟩
      · exact (Subgroup.connectedComponentOfOne B).inv_mem h.2
      · simp [hh]
    rw [hu]
    exact isSigmaCompact_iUnion _ (fun q => hσ0.image (continuous_const.mul continuous_id))
  have hopen : IsOpenMap ψ := MonoidHom.isOpenMap_of_sigmaCompact ψ hsurj hcont
  have hU : IsOpen (ψ '' connectedComponent (1 : B)) := hopen _ isOpen_connectedComponent
  have hHo : IsOpen (((Subgroup.connectedComponentOfOne B).map ψ : Subgroup C) : Set C) := hU
  have hHc : IsClosed (((Subgroup.connectedComponentOfOne B).map ψ : Subgroup C) : Set C) :=
    Subgroup.isClosed_of_isOpen _ hHo
  have hfin : (((Subgroup.connectedComponentOfOne B).map ψ : Subgroup C) : Set C) = Set.univ :=
    IsClopen.eq_univ ⟨hHc, hHo⟩ ⟨1, Subgroup.one_mem _⟩
  exact hfin
