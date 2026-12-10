import OMAStatements.S_mo_262185
import Mathlib

open scoped Pointwise in
theorem OMA.aux262_sigma {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    [LocallyCompactSpace B] [LocallyConnectedSpace B]
    [Countable (B ⧸ Subgroup.connectedComponentOfOne B)] : SigmaCompactSpace B := by
  obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds (1 : B)
  set V : Set B := K ∩ K⁻¹ with hV
  have hVn : V ∈ nhds (1 : B) := by
    exact Filter.inter_mem hKn (inv_mem_nhds_one B hKn)
  have hVc : IsCompact V := hKc.inter_right (hKc.inv.isClosed)
  have hVinv : V⁻¹ = V := by
    rw [hV, Set.inter_inv, inv_inv, Set.inter_comm]
  have hpow : ∀ n : ℕ, IsCompact (V ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact ih.mul hVc
  let H := Subgroup.closure V
  have hH : (H : Set B) ⊆ ⋃ n : ℕ, V ^ n := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact Set.mem_iUnion.2 ⟨1, by simpa using hx⟩
    | one => exact Set.mem_iUnion.2 ⟨0, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
      exact Set.mem_iUnion.2 ⟨m + n, by rw [pow_add]; exact Set.mul_mem_mul hm hn⟩
    | inv x _ hx =>
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
      refine Set.mem_iUnion.2 ⟨m, ?_⟩
      have : x⁻¹ ∈ (V ^ m)⁻¹ := by simpa using hm
      rwa [← inv_pow, hVinv] at this
  have hHo : IsOpen (H : Set B) :=
    H.isOpen_of_mem_nhds (Filter.mem_of_superset hVn (Subgroup.subset_closure))
  have hHc : IsClosed (H : Set B) := H.isClosed_of_isOpen hHo
  have h0 : connectedComponent (1 : B) ⊆ (H : Set B) :=
    IsClopen.connectedComponent_subset ⟨hHc, hHo⟩ H.one_mem
  let S : Set (Set B) := Set.range
    (fun p : (B ⧸ Subgroup.connectedComponentOfOne B) × ℕ => p.1.out • (V ^ p.2))
  refine SigmaCompactSpace.of_countable S (Set.countable_range _) ?_ ?_
  · rintro s ⟨p, rfl⟩
    exact (hpow p.2).smul _
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.connectedComponentOfOne B) x
    have hm1 : (h : B)⁻¹ ∈ Subgroup.connectedComponentOfOne B := Subgroup.inv_mem _ h.2
    have hmem : (h : B)⁻¹ ∈ (H : Set B) := h0 hm1
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hH hmem)
    refine Set.mem_sUnion.2 ⟨_, ⟨((QuotientGroup.mk x : B ⧸ _), n), rfl⟩, ?_⟩
    simp only
    rw [hh]
    exact ⟨_, hn, by simp⟩

open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_262185.main := by
  intro d e B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ ψ hψ hsurj
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) B
  have : LocallyConnectedSpace B :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) B
  have : LocallyCompactSpace C := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin e)) C
  have : SigmaCompactSpace B := OMA.aux262_sigma
  have hcont : Continuous ψ := hψ.continuous
  have hopen : IsOpenMap ψ := ψ.isOpenMap_of_sigmaCompact hsurj hcont
  let L := (Subgroup.connectedComponentOfOne B).map ψ
  have hLo : IsOpen (L : Set C) := by
    show IsOpen (ψ '' connectedComponent (1 : B))
    exact hopen _ isOpen_connectedComponent
  have hLc : IsClosed (L : Set C) := L.isClosed_of_isOpen hLo
  exact IsClopen.eq_univ ⟨hLc, hLo⟩ ⟨1, L.one_mem⟩
