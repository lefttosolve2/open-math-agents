import OMAStatements.S_mo_336164

-- Reduction mo-336164.R1 of uniqueness of a volume-maximizing isometric sphere
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_336164_R1

open OMA.S_mo_336164 MeasureTheory Topology Bundle Set Metric
open scoped Manifold Bundle ENNReal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/03d16c4ff936ae8da7f7981adda1121b5b6d8ee1/proofs/mo-121036.lean#L120-L125 (via LTS Wiki)
private theorem iso_iter {α : Type*} [PseudoMetricSpace α] {f : α → α} (hf : Isometry f) :
    ∀ n : ℕ, Isometry f^[n]
  | 0 => isometry_id
  | n + 1 => by
    rw [Function.iterate_succ]
    exact (iso_iter hf n).comp hf

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/03d16c4ff936ae8da7f7981adda1121b5b6d8ee1/proofs/mo-121036.lean#L128-L156 (via LTS Wiki)
private theorem isometry_surjective_of_compact {K : Type*} [MetricSpace K] [CompactSpace K]
    {f : K → K} (hf : Isometry f) : Function.Surjective f := by
  intro y
  by_contra hy
  push Not at hy
  have : Nonempty K := ⟨y⟩
  have hc : IsCompact (range f) := isCompact_range hf.continuous
  have hne : (range f).Nonempty := range_nonempty f
  have hnot : y ∉ range f := by rintro ⟨x, rfl⟩; exact hy x rfl
  have hδ : 0 < infDist y (range f) :=
    (hc.isClosed.notMem_iff_infDist_pos hne).1 hnot
  set δ := infDist y (range f)
  set a : ℕ → K := fun n => f^[n] y
  have hsep : ∀ m n, m < n → δ ≤ dist (a n) (a m) := by
    intro m n hmn
    obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
    have h1 : a (m + (k + 1)) = f^[m] (f (f^[k] y)) := by
      simp only [a]
      rw [Function.iterate_add_apply, Function.iterate_succ_apply']
    rw [h1, show a m = f^[m] y from rfl, (iso_iter hf m).dist_eq, dist_comm]
    exact infDist_le_dist_of_mem (mem_range_self _)
  obtain ⟨b, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := a) (fun n => mem_univ _)
  have hcs := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcs
  obtain ⟨N, hN⟩ := hcs δ hδ
  have h1 := hN (N + 1) (by omega) N le_rfl
  have h2 := hsep (φ N) (φ (N + 1)) (hφ (by omega))
  simp only [Function.comp] at h1
  linarith

/-- Between maximizing images, there is a map preserving their Euclidean chord distances. -/
def H1 : Prop :=
    ∀ (M : Type) [EMetricSpace M] [ChartedSpace Plane M]
      [IsManifold (𝓘(ℝ, Plane)) ⊤ M]
      [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, Plane)) x)]
      [IsContMDiffRiemannianBundle (𝓘(ℝ, Plane)) ⊤ Plane
        (fun x : M => TangentSpace (𝓘(ℝ, Plane)) x)]
      [IsRiemannianManifold (𝓘(ℝ, Plane)) M],
      Nonempty (M ≃ₜ Metric.sphere (0 : Ambient) 1) →
      ∀ f g : M → Ambient,
        IsLengthPreservingEmbedding f → IsLengthPreservingEmbedding g →
        (∀ h : M → Ambient, IsLengthPreservingEmbedding h →
          enclosedVolume (Set.range h) ≤ enclosedVolume (Set.range f) ∧
          enclosedVolume (Set.range h) ≤ enclosedVolume (Set.range g)) →
        ∃ φ : Set.range f → Set.range g, Isometry φ

/-- An isometry defined on a subset of Euclidean space extends to a rigid motion. -/
def H2 : Prop :=
    ∀ (S : Set Ambient) (φ : S → Ambient), Isometry φ →
      ∃ e : Ambient ≃ᵢ Ambient, ∀ x : S, e x = φ x

theorem main : H1 → H2 → type_of% @OMA.S_mo_336164.main := by
  intro hCompare hExtend M _ _ _ _ _ _ hSphere f g hf hg hmax
  obtain ⟨φ, hφ⟩ := hCompare M hSphere f g hf hg hmax
  obtain ⟨ψ, hψ⟩ := hCompare M hSphere g f hg hf fun h hh =>
    ⟨(hmax h hh).2, (hmax h hh).1⟩
  obtain ⟨homeo⟩ := hSphere
  letI : CompactSpace M := homeo.symm.compactSpace
  letI : CompactSpace (Set.range g) :=
    isCompact_iff_compactSpace.mp (isCompact_range hg.1.continuous)
  have honto : Function.Surjective φ :=
    Function.Surjective.of_comp (isometry_surjective_of_compact (hφ.comp hψ))
  obtain ⟨e, he⟩ := hExtend (Set.range f) (fun x => (φ x).val)
    (isometry_subtype_coe.comp hφ)
  refine ⟨e, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [he ⟨x, hx⟩]
    exact (φ ⟨x, hx⟩).property
  · intro y hy
    obtain ⟨x, hx⟩ := honto ⟨y, hy⟩
    exact ⟨x, x.property, (he x).trans (congrArg Subtype.val hx)⟩

end OMA.R_mo_336164_R1
