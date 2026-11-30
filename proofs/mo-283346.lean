import OMAStatements.S_mo_283346

open Set TopologicalSpace
open scoped Topology

namespace OMA.S_mo_283346

universe u

/-- A continuous test into a compact Hausdorff space. -/
private structure CompactTest (X : Type u) [TopologicalSpace X] where
  target : Type u
  topology : TopologicalSpace target
  compact : @CompactSpace target topology
  hausdorff : @T2Space target topology
  map : @ContinuousMap X target inferInstance topology

/-- The Vietoris topology restricted to the closed sets. -/
private abbrev closedVietoris (X : Type u) [TopologicalSpace X] : TopologicalSpace (Closeds X) :=
  .induced (fun s : Closeds X => (s : Set X)) (.vietoris X)

/-- The initial topology for the tests taking values in Vietoris hyperspaces. -/
private abbrev testTopology (X : Type u) [TopologicalSpace X] : TopologicalSpace (Closeds X) :=
  ⨅ T : CompactTest X,
    .induced (@closureImage X T.target inferInstance T.topology T.map)
      (@closedVietoris T.target T.topology)

private theorem closureImage_comp {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    closureImage g ∘ closureImage f = closureImage (g.comp f) := by
  funext s
  apply Closeds.ext
  change closure (g '' closure (f '' (s : Set X))) = closure ((g ∘ f) '' (s : Set X))
  rw [closure_image_closure g.continuous, image_image]
  rfl

private theorem continuous_closureImage {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Continuous[testTopology X, testTopology Y] (closureImage f) := by
  unfold testTopology
  refine continuous_iInf_rng.mpr fun T => continuous_induced_rng.mpr ?_
  let _ := T.topology
  let g : C(Y, T.target) := T.map
  change Continuous[testTopology X, closedVietoris T.target] (closureImage g ∘ closureImage f)
  rw [closureImage_comp f g]
  let composed : CompactTest X := ⟨T.target, T.topology, T.compact, T.hausdorff, g.comp f⟩
  exact continuous_iInf_dom (i := composed) continuous_induced_dom

private theorem testTopology_eq_vietoris (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : testTopology X = closedVietoris X := by
  apply le_antisymm
  · let identity : CompactTest X :=
      ⟨X, inferInstance, inferInstance, inferInstance, ContinuousMap.id X⟩
    have hidentity : closureImage (ContinuousMap.id X) = id := by
      funext s
      apply Closeds.ext
      change closure (id '' (s : Set X)) = (s : Set X)
      rw [image_id, s.isClosed.closure_eq]
    calc
      testTopology X ≤
          TopologicalSpace.induced (closureImage (ContinuousMap.id X)) (closedVietoris X) :=
        iInf_le _ identity
      _ = closedVietoris X := by
        rw [hidentity]
        exact @induced_id _ (closedVietoris X)
  · refine le_iInf fun T => continuous_iff_le_induced.mp ?_
    let _ := T.topology
    let _ := T.hausdorff
    let g : C(X, T.target) := T.map
    change Continuous[closedVietoris X, closedVietoris T.target] (closureImage g)
    apply continuous_induced_rng.mpr
    have hclosed (s : Closeds X) : IsClosed (g '' (s : Set X)) :=
      (s.isClosed.isCompact.image g.continuous).isClosed
    have hcoe : (fun s : Closeds T.target => (s : Set T.target)) ∘ closureImage g =
        (fun a : Set X => g '' a) ∘ (fun s : Closeds X => (s : Set X)) := by
      funext s
      exact (hclosed s).closure_eq
    rw [hcoe]
    have himage : Continuous[.vietoris X, .vietoris T.target] (fun a : Set X => g '' a) :=
      g.continuous.image_vietoris
    have hinclude : Continuous[closedVietoris X, .vietoris X] (fun s : Closeds X => (s : Set X)) :=
      continuous_induced_dom
    exact @Continuous.comp _ _ _ (closedVietoris X) (.vietoris X) (.vietoris T.target)
      _ _ himage hinclude

private theorem hausdorff_eq_vietoris (X : Type u) [UniformSpace X] [CompactSpace X] :
    (@Closeds.uniformSpace X inferInstance).toTopologicalSpace = closedVietoris X := by
  apply TopologicalSpace.ext_nhds
  intro s
  let coe : Closeds X → Set X := fun t => (t : Set X)
  change @nhds _ (.induced coe (UniformSpace.hausdorff X).toTopologicalSpace) s =
    @nhds _ (.induced coe (.vietoris X)) s
  simp only [nhds_induced]
  rw [s.isClosed.isCompact.nhds_hausdorff_eq_nhds_vietoris]

end OMA.S_mo_283346

open OMA.S_mo_283346 in
theorem OMA.solution : type_of% @OMA.S_mo_283346.main := by
  refine ⟨fun X t => @testTopology X t, ?_, ?_⟩
  · intro X Y _ _ f
    exact continuous_closureImage f
  · intro X _ _
    exact (testTopology_eq_vietoris X).trans (hausdorff_eq_vietoris X).symm
