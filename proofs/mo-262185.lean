import OMAStatements.S_mo_262185

open scoped Manifold ContDiff Pointwise
open Set

namespace OMA.X_mo_262185

theorem pow_compact {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {W : Set G} (hW : IsCompact W) : ∀ n : ℕ, IsCompact (W ^ n)
  | 0 => by simpa using (isCompact_singleton : IsCompact ({1} : Set G))
  | n + 1 => by rw [pow_succ]; exact (pow_compact hW n).mul hW

theorem closure_sub {G : Type*} [Group G] {W : Set G} (hW : W⁻¹ = W) :
    ((Subgroup.closure W : Subgroup G) : Set G) ⊆ ⋃ n : ℕ, W ^ n := by
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x h => exact mem_iUnion.2 ⟨1, by simpa using h⟩
  | one => exact mem_iUnion.2 ⟨0, by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨m, hm⟩ := mem_iUnion.1 ihx
    obtain ⟨n, hn⟩ := mem_iUnion.1 ihy
    exact mem_iUnion.2 ⟨m + n, by rw [pow_add]; exact Set.mul_mem_mul hm hn⟩
  | inv x _ ihx =>
    obtain ⟨n, hn⟩ := mem_iUnion.1 ihx
    refine mem_iUnion.2 ⟨n, ?_⟩
    have : x⁻¹ ∈ (W ^ n)⁻¹ := by simpa using hn
    rwa [← inv_pow, hW] at this

theorem sigma {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [LocallyConnectedSpace G]
    [Countable (G ⧸ Subgroup.connectedComponentOfOne G)] : SigmaCompactSpace G := by
  obtain ⟨V, hVc, hV1⟩ := exists_compact_mem_nhds (1 : G)
  set W := V ∩ V⁻¹ with hWdef
  have hWc : IsCompact W := hVc.inter_right hVc.inv.isClosed
  have hW1 : W ∈ nhds (1 : G) := Filter.inter_mem hV1 (inv_mem_nhds_one G hV1)
  have hWs : W⁻¹ = W := by rw [hWdef, Set.inter_inv, inv_inv, Set.inter_comm]
  set U := Subgroup.closure W
  have hUo : IsOpen (U : Set G) :=
    Subgroup.isOpen_of_mem_nhds U (Filter.mem_of_superset hW1 Subgroup.subset_closure)
  have hUc : IsClosed (U : Set G) := Subgroup.isClosed_of_isOpen U hUo
  have h0 : connectedComponent (1 : G) ⊆ (U : Set G) :=
    IsClopen.connectedComponent_subset ⟨hUc, hUo⟩ U.one_mem
  refine SigmaCompactSpace.of_countable
    (range fun p : (G ⧸ Subgroup.connectedComponentOfOne G) × ℕ =>
      (fun x => p.1.out * x) '' (W ^ p.2)) (countable_range _) ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact (pow_compact hWc p.2).image (continuous_const_mul _)
  · refine eq_univ_of_forall fun x => ?_
    set q : G ⧸ Subgroup.connectedComponentOfOne G := QuotientGroup.mk x
    have hq : (q.out)⁻¹ * x ∈ Subgroup.connectedComponentOfOne G := by
      have := QuotientGroup.out_eq' q
      rw [← QuotientGroup.leftRel_apply]
      exact Quotient.exact' this
    obtain ⟨n, hn⟩ := mem_iUnion.1 (closure_sub hWs (h0 hq))
    exact mem_sUnion.2 ⟨_, ⟨(q, n), rfl⟩, ⟨_, hn, by group⟩⟩

end OMA.X_mo_262185

theorem OMA.solution : type_of% @OMA.S_mo_262185.main := by
  intro d e B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ ψ hψ hs
  haveI : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) B
  haveI : LocallyConnectedSpace B :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) B
  haveI : LocallyCompactSpace C := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin e)) C
  haveI : SigmaCompactSpace B := OMA.X_mo_262185.sigma
  have hopen : IsOpenMap ψ := ψ.isOpenMap_of_sigmaCompact hs hψ.continuous
  set H := (Subgroup.connectedComponentOfOne B).map ψ
  have hH : (H : Set C) = ψ '' connectedComponent (1 : B) := rfl
  have hHo : IsOpen (H : Set C) := by
    rw [hH]; exact hopen _ isOpen_connectedComponent
  have hHc : IsClosed (H : Set C) := Subgroup.isClosed_of_isOpen H hHo
  rw [← hH]
  exact IsClopen.eq_univ ⟨hHc, hHo⟩ ⟨1, H.one_mem⟩
