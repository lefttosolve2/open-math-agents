import OMAStatements.S_mo_503433

open Set Topology TopologicalSpace
open OMA.S_mo_503433

variable {K S : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
  [MetricSpace S] [CompactSpace S]

open Metric Filter

omit [CompactSpace S] in
private lemma graph_mem (f : C(K, S)) (p : K × S) :
    p ∈ graph f ↔ p.2 = f p.1 := by
  change p ∈ (graph f : Set (K × S)) ↔ _
  change p ∈ Set.univ.image (fun x : K => (x, f x)) ↔ _
  rw [Set.image_univ]
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro h
    exact ⟨p.1, Prod.ext rfl h.symm⟩

omit [CompactSpace S] in
private lemma continuous_graph : Continuous (graph : C(K, S) → NonemptyCompacts (K × S)) := by
  unfold graph
  apply Continuous.nonemptyCompacts_map' continuous_const
  fun_prop

omit [CompactSpace K] [Nonempty K] in
private lemma continuous_push :
    Continuous (fun p : C(S, S) × NonemptyCompacts (K × S) => push p.1 p.2) := by
  unfold push
  apply Continuous.nonemptyCompacts_map' continuous_snd
  fun_prop

omit [CompactSpace S] in
private lemma graph_push (h : C(S, S)) (f : C(K, S)) :
    push h (graph f) = graph (h.comp f) := by
  ext p
  change p ∈ (push h (graph f) : Set (K × S)) ↔ p ∈ graph (h.comp f)
  rw [graph_mem]
  change p ∈ (fun q : K × S => (q.1, h q.2)) '' (graph f : Set (K × S)) ↔ _
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact congrArg h ((graph_mem f q).mp hq)
  · intro hp
    exact ⟨(p.1, f p.1), (graph_mem f _).mpr rfl, Prod.ext rfl hp.symm⟩

omit [CompactSpace S] in
private lemma graph_bound (f : C(K, S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : C(K, S), dist (graph g) (graph f) < δ → dist g f < ε := by
  obtain ⟨r, hr, hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (by positivity)
  refine ⟨min r (ε / 4), lt_min hr (by positivity), ?_⟩
  intro g hg
  have hη : hausdorffDist (graph g : Set (K × S)) (graph f) < min r (ε / 4) := hg
  have hfin : hausdorffEDist (graph g : Set (K × S)) (graph f) ≠ ⊤ :=
    edist_ne_top (graph g) (graph f)
  have hpt (x : K) : dist (g x) (f x) ≤ 3 * ε / 4 := by
    obtain ⟨p, hp, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt
      ((graph_mem g (x, g x)).mpr rfl) hη hfin
    have h1 : dist x p.1 < r :=
      (le_max_left _ _).trans_lt ((show max (dist x p.1) (dist (g x) p.2) < _ from hdist).trans_le
        (min_le_left _ _))
    have h2 : dist (g x) p.2 < ε / 4 :=
      (le_max_right _ _).trans_lt ((show max (dist x p.1) (dist (g x) p.2) < _ from hdist).trans_le
        (min_le_right _ _))
    have hp' := (graph_mem f p).mp hp
    have h3 := hf h1
    have ht := dist_triangle (g x) p.2 (f x)
    rw [hp', dist_comm (f p.1)] at ht
    rw [hp'] at h2
    linarith
  exact ((ContinuousMap.dist_le_iff_of_nonempty).mpr hpt).trans_lt (by linarith)

private lemma graph_embedding : IsEmbedding (graph : C(K, S) → NonemptyCompacts (K × S)) := by
  refine ⟨isInducing_iff_nhds.mpr fun f => ?_, ?_⟩
  · apply le_antisymm ((continuous_graph.tendsto f).le_comap)
    intro U hU
    obtain ⟨ε, hε, hsubset⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨δ, hδ, hball⟩ := graph_bound f hε
    exact Filter.mem_comap.mpr ⟨ball (graph f) δ, ball_mem_nhds _ hδ,
      fun g hg => hsubset (hball g hg)⟩
  · intro f g h
    ext x
    have hm : (x, f x) ∈ graph g := h ▸ (graph_mem f (x, f x)).mpr rfl
    exact (graph_mem g _).mp hm

theorem OMA.solution : type_of% @OMA.S_mo_503433.main := by
  intro K S _ _ _ _ _
  refine ⟨graph_embedding.comp IsEmbedding.subtypeVal, isClosed_closure.isCompact,
    continuous_push, ?_, (fun h f => graph_push h f.val), ?_, ?_⟩
  · intro h hh
    apply Set.MapsTo.closure _ (continuous_push.comp (continuous_const.prodMk continuous_id))
    rintro _ ⟨f, rfl⟩
    exact ⟨⟨h.comp f.val, hh.injective.comp f.property⟩, (graph_push h f.val).symm⟩
  · intro c
    apply SetLike.coe_injective
    change id '' (c : Set (K × S)) = c
    exact Set.image_id _
  · intro h j c
    apply SetLike.coe_injective
    change (fun p : K × S => (p.1, h (j p.2))) '' (c : Set (K × S)) =
      (fun p : K × S => (p.1, h p.2)) '' ((fun p : K × S => (p.1, j p.2)) '' c)
    rw [Set.image_image]
