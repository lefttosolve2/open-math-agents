import OMAStatements.S_mo_507075

open Set Function Topology
open scoped ContDiff Manifold

namespace OMA.Mo507075

lemma discrete_counter {X Y : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [TopologicalSpace Y] [IndiscreteTopology Y] {f : X → Y}
    {a b : X} (hab : f a ≠ f b) :
    ¬ Nonempty (Homeomorph (Quotient (Setoid.ker f)) (Set.range f)) := by
  rintro ⟨e⟩
  let q := Quotient.mk (Setoid.ker f)
  have hd : q a ≠ q b := fun h => hab (Quotient.exact h)
  have ho : IsOpen ({q a} : Set (Quotient (Setoid.ker f))) :=
    isQuotientMap_quotient_mk'.isOpen_preimage.mp (isOpen_discrete _)
  obtain ⟨V, hV, heq⟩ := isOpen_induced_iff.mp (e.isOpenMap _ ho)
  rcases (IndiscreteTopology.isOpen_iff V).mp hV with h | h
  · have hh : e (q a) ∈ e '' ({q a} : Set _) := mem_image_of_mem _ (mem_singleton _)
    rw [← heq, h] at hh
    exact hh
  · have hh : e (q b) ∈ e '' ({q a} : Set _) := by rw [← heq, h]; trivial
    obtain ⟨z, hz, hzb⟩ := hh
    exact hd ((mem_singleton_iff.mp hz).symm.trans (e.injective hzb))

section Transport

variable {X Y H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H]

abbrev pullCharts [ChartedSpace H Y] (e : X ≃ₜ Y) : ChartedSpace H X where
  atlas := e.transOpenPartialHomeomorph '' atlas H Y
  chartAt x := e.transOpenPartialHomeomorph (chartAt H (e x))
  mem_chart_source x := mem_chart_source H (e x)
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas H (e x))

lemma pullTransition (e : X ≃ₜ Y) (a b : OpenPartialHomeomorph Y H) :
    (e.transOpenPartialHomeomorph a).symm.trans (e.transOpenPartialHomeomorph b) =
      a.symm.trans b := by
  apply OpenPartialHomeomorph.ext
  · intro x
    simp [Function.comp_def]
  · intro x
    simp [Function.comp_def]
  · ext x
    simp

end Transport

section SmoothTransport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]

lemma pullManifold (e : X ≃ₜ Y) [IsManifold (𝓡 n) ∞ Y] :
    letI := pullCharts (H := EuclideanSpace ℝ (Fin n)) e
    IsManifold (𝓡 n) ∞ X := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) X := pullCharts e
  change IsManifold (𝓡 n) ∞ X
  refine { compatible := ?_ }
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  rw [pullTransition]
  exact (contDiffGroupoid ∞ (𝓡 n)).compatible ha hb

lemma pullSmooth (e : X ≃ₜ Y) :
    letI := pullCharts (H := EuclideanSpace ℝ (Fin n)) e
    ContMDiff (𝓡 n) (𝓡 n) ∞ (e : X → Y) ∧
      ContMDiff (𝓡 n) (𝓡 n) ∞ (e.symm : Y → X) := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) X := pullCharts e
  change ContMDiff (𝓡 n) (𝓡 n) ∞ (e : X → Y) ∧ ContMDiff (𝓡 n) (𝓡 n) ∞ (e.symm : Y → X)
  have hchart (x : X) : chartAt (EuclideanSpace ℝ (Fin n)) x =
      e.transOpenPartialHomeomorph (chartAt (EuclideanSpace ℝ (Fin n)) (e x)) := rfl
  constructor
  · intro x
    refine contMDiffAt_iff.mpr ⟨e.continuous.continuousAt, ?_⟩
    have h := (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓡 n) (n := ∞) (x := e x))).2
    simpa [extChartAt, OpenPartialHomeomorph.extend, hchart, Function.comp_def] using h
  · intro y
    refine contMDiffAt_iff.mpr ⟨e.symm.continuous.continuousAt, ?_⟩
    have h := (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓡 n) (n := ∞) (x := y))).2
    simpa [extChartAt, OpenPartialHomeomorph.extend, hchart, Function.comp_def] using h

end SmoothTransport

lemma localLift {m n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    {U : TopologicalSpace.Opens Y} {g : X → U}
    (hf : IsLocalDiffeomorph (𝓡 m) (𝓡 n) ∞ (Subtype.val ∘ g)) :
    IsLocalDiffeomorph (𝓡 m) (𝓡 n) ∞ g := by
  intro x
  letI : Nonempty U := ⟨g x⟩
  have he : IsOpenEmbedding (Subtype.val : U → Y) := U.2.isOpenEmbedding_subtypeVal
  let p := he.toOpenPartialHomeomorph (Subtype.val : U → Y)
  let d : PartialDiffeomorph (𝓡 n) (𝓡 n) U Y ∞ := {
    toPartialEquiv := p.toPartialEquiv
    open_source := p.open_source
    open_target := p.open_target
    contMDiffOn_toFun := by
      change ContMDiffOn (𝓡 n) (𝓡 n) ∞ (Subtype.val : U → Y) p.source
      exact contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := by
      change ContMDiffOn (𝓡 n) (𝓡 n) ∞ p.symm p.target
      intro y hy
      apply (ContMDiffWithinAt.subtypeVal_comp_iff U _ _ _).mp
      exact contMDiffWithinAt_id.congr (fun z hz => p.right_inv hz) (p.right_inv hy) }
  obtain ⟨q, hx, hq⟩ := hf x
  have ht (z : X) (hz : z ∈ q.source) : q z ∈ p.target := by
    rw [show p.target = range (Subtype.val : U → Y) from he.toOpenPartialHomeomorph_target _]
    exact ⟨g z, hq hz⟩
  refine ⟨q.trans d.symm, ⟨hx, ht x hx⟩, ?_⟩
  intro z hz
  change g z = p.symm (q z)
  apply Subtype.ext
  exact (hq hz.1).trans (p.right_inv (ht z hz.1)).symm

end OMA.Mo507075

open OMA.Mo507075

theorem OMA.solution : type_of% @OMA.S_mo_507075.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _ f hf hp _
    exact ⟨Homeomorph.quotientKerEquivRange (hp.isClosedMap.isStrictMap hf)⟩
  · intro h
    let X := ULift Bool
    let Y := ULift (Bool × Unit)
    letI : TopologicalSpace X := ⊥
    letI : TopologicalSpace Y := ⊤
    letI : DiscreteTopology X := ⟨rfl⟩
    letI : IndiscreteTopology Y := ⟨rfl⟩
    let f : X → Y := fun x => ⟨(x.down, ())⟩
    have hn : f ⟨false⟩ ≠ f ⟨true⟩ := by intro he; cases he
    exact discrete_counter hn (h X Y f continuous_of_indiscreteTopology
      (fun _ _ => (Set.toFinite _).isCompact) (fun _ => Set.toFinite _))
  · intro m n X Y _ _ _ _ _ _ _ _ _ _ f hf _ _ hl
    refine ⟨hl.isOpen_range, ?_⟩
    let U : TopologicalSpace.Opens Y := ⟨range f, hl.isOpen_range⟩
    let e : Quotient (Setoid.ker f) ≃ₜ U := Homeomorph.quotientKerEquivRange (hl.isOpenMap.isStrictMap hf)
    letI c := pullCharts (H := EuclideanSpace ℝ (Fin n)) e
    let d : Diffeomorph (𝓡 n) (𝓡 n) (Quotient (Setoid.ker f)) U ∞ :=
      { toEquiv := e.toEquiv, contMDiff_toFun := (pullSmooth e).1, contMDiff_invFun := (pullSmooth e).2 }
    refine ⟨c, pullManifold e, ?_, d, fun x => rfl⟩
    let g : X → U := fun x => ⟨f x, mem_range_self x⟩
    have hd (x : X) : d (Quotient.mk (Setoid.ker f) x) = g x := rfl
    have heq : (d.symm : U → Quotient (Setoid.ker f)) ∘ g =
        Quotient.mk (Setoid.ker f) := by
      funext x
      exact (congrArg (fun z : U => d.symm z) (hd x).symm).trans (d.symm_apply_apply _)
    rw [← heq]
    intro x
    exact IsLocalDiffeomorphAt.comp (𝓡 n) (Quotient (Setoid.ker f))
      (localLift (g := g) hl x) (d.symm.isLocalDiffeomorph (g x))
