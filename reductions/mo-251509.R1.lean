import OMAStatements.S_mo_251509

-- Reduction mo-251509.R1 of Is there a normal non-collectionwise Hausdorff manifold?
-- Credit: @para1lel
-- Gruenhage and Nyikos, Mary Ellen's Conjectures, Conjecture 1,
-- identify closed discrete Gδ sets as the criterion for normal manifolds.

namespace OMA.R_mo_251509_R1

open Set Topology Filter
open scoped Ordinal

universe u

/-- The remaining manifold question is whether its closed discrete sets are Gδ. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [NormalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X],
    ∀ D : Set X, IsClosed D → DiscreteTopology D → IsGδ D

/-- A closed discrete Gδ set can be separated using local compactness and local connectedness. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [NormalSpace X]
    [LocallyCompactSpace X] [LocallyConnectedSpace X],
    ∀ D : Set X, IsClosed D → DiscreteTopology D → IsGδ D →
      ∃ U : D → Set X,
        (∀ x, IsOpen (U x) ∧ U x ∩ D = {x.val}) ∧
        Pairwise (fun x y => Disjoint (U x) (U y))

section UniverseTransport

private theorem small_closure {X : Type u} [TopologicalSpace X] [T2Space X]
    [FirstCountableTopology X] (S : Set X) [Small.{0} S] : Small.{0} (closure S) := by
  classical
  choose seq hmem hlim using fun x : closure S => mem_closure_iff_seq_limit.mp x.property
  let encode (x : closure S) (n : ℕ) : S := ⟨seq x n, hmem x n⟩
  apply small_of_injective (f := encode)
  intro x y hxy
  have hs : seq x = seq y := funext fun n => Subtype.ext_iff.mp (congrFun hxy n)
  exact Subtype.ext (tendsto_nhds_unique (hs ▸ hlim x) (hlim y))

/-- A connected Hausdorff space with small first-countable charts is small. The union of
the stages indexed by the countable ordinals is closed by the sequence criterion. -/
private theorem small_of_connected_charted (H : Type) [TopologicalSpace H]
    [FirstCountableTopology H] (X : Type u) [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [ChartedSpace H X] : Small.{0} X := by
  classical
  let : FirstCountableTopology X := ⟨fun x => by
    rw [← (chartAt H x).symm_map_nhds_eq (mem_chart_source H x)]
    infer_instance⟩
  let J := Set.Iio (ω₁ : Ordinal.{0})
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let B := (chartAt H x₀).source
  let cover (S : Set X) := ⋃ x : S, (chartAt H (x : X)).source
  have smallSource (x : X) : Small.{0} (chartAt H x).source :=
    small_of_injective (f := fun y : (chartAt H x).source => chartAt H x y.val)
      (fun a b hab => Subtype.ext ((chartAt H x).injOn a.property b.property hab))
  let (S : Set X) [Small.{0} S] : Small.{0} (cover S) :=
    small_iUnion fun x : S => (chartAt H (x : X)).source
  let : Small.{0} B := smallSource x₀
  let F : J → Set X := wellFounded_lt.fix fun j earlier =>
    B ∪ ⋃ i : Set.Iio j, cover (closure (earlier i.val i.property))
  have hF (j : J) : F j = B ∪ ⋃ i : Set.Iio j, cover (closure (F i.val)) := by
    dsimp only [F]
    rw [WellFounded.fix_eq]
  have smallF (j : J) : Small.{0} (F j) := by
    refine wellFounded_lt.induction (C := fun i : J => Small.{0} (F i)) j ?_
    intro i ih
    rw [hF]
    let (l : Set.Iio i) : Small.{0} (F l.val) := ih l.val (mem_Iio.1 l.property)
    let (l : Set.Iio i) : Small.{0} (closure (F l.val)) := small_closure _
    infer_instance
  have openF (j : J) : IsOpen (F j) := by
    rw [hF]
    exact (chartAt H x₀).open_source.union
      (isOpen_iUnion fun _ => isOpen_iUnion fun x => (chartAt H (x : X)).open_source)
  have closure_subset_stage {i j : J} (hij : i < j) : closure (F i) ⊆ F j := by
    intro x hx
    rw [hF]
    exact Or.inr (mem_iUnion.mpr ⟨⟨i, hij⟩, mem_iUnion.mpr
      ⟨⟨x, hx⟩, mem_chart_source H x⟩⟩)
  let S := ⋃ j : J, F j
  have Sclosed : IsClosed S := by
    apply closure_subset_iff_isClosed.mp
    intro x hx
    obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp hx
    choose j hj using fun n => mem_iUnion.mp (hseq n)
    let sup : Ordinal.{0} := ⨆ n, (j n).val
    have hsup : sup < (ω₁ : Ordinal.{0}) := Ordinal.iSup_lt_omega_one fun n => (j n).property
    let next (i : J) : J := ⟨Order.succ i.val, (Cardinal.isSuccLimit_omega 1).succ_lt i.property⟩
    let k : J := next ⟨sup, hsup⟩
    have hbound (n : ℕ) : j n < k := by
      have hb : BddAbove (range fun n => (j n).val) :=
        ⟨ω₁, by rintro _ ⟨m, rfl⟩; exact (j m).property.le⟩
      exact (le_ciSup hb n).trans_lt (Order.lt_succ_of_not_isMax (not_isMax sup))
    have hxk : x ∈ closure (F k) := mem_closure_iff_seq_limit.mpr
      ⟨seq, fun n => closure_subset_stage (hbound n) (subset_closure (hj n)), hlim⟩
    have hk : k < next k := by
      change k.val < Order.succ k.val
      exact Order.lt_succ_of_not_isMax (not_isMax k.val)
    exact mem_iUnion.mpr ⟨next k, closure_subset_stage hk hxk⟩
  have x₀S : x₀ ∈ S := by
    let zero : J := ⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩
    refine mem_iUnion.mpr ⟨zero, ?_⟩
    rw [hF]
    exact Or.inl (mem_chart_source H x₀)
  have hS : S = univ := IsClopen.eq_univ ⟨Sclosed, isOpen_iUnion openF⟩ ⟨x₀, x₀S⟩
  let (j : J) : Small.{0} (F j) := smallF j
  let : Small.{0} S := small_iUnion F
  exact small_of_injective
    (f := fun x : X => (⟨x, hS.symm ▸ mem_univ x⟩ : S)) (fun _ _ h => Subtype.ext_iff.mp h)

end UniverseTransport

theorem main : H1 → H2 → type_of% @OMA.S_mo_251509.main := by
  intro hGδ separate n X _ _ _ _ _ D hD hdisc
  let : Small.{0} X := small_of_connected_charted (EuclideanSpace ℝ (Fin n)) X
  let X₀ := Shrink.{0} X
  let e₀ : X ≃ X₀ := equivShrink X
  let : TopologicalSpace X₀ := TopologicalSpace.induced e₀.symm inferInstance
  let e : X ≃ₜ X₀ := (e₀.symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm
  let : T2Space X₀ := e.t2Space
  let : ConnectedSpace X₀ := e.connectedSpace_iff.mp inferInstance
  let : NormalSpace X₀ := e.normalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) X₀ := e.chartedSpace
  let : LocallyCompactSpace X₀ :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) X₀
  let : LocallyConnectedSpace X₀ :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) X₀
  let D₀ := e.symm ⁻¹' D
  let ed : D ≃ₜ D₀ := e.subtype fun x => by simp [D₀]
  have hd₀ : IsClosed D₀ := hD.preimage e.symm.continuous
  let : DiscreteTopology D := hdisc
  have hdisc₀ : DiscreteTopology D₀ := ed.discreteTopology
  obtain ⟨U, hU, hp⟩ := separate X₀ D₀ hd₀ hdisc₀ (hGδ n X₀ D₀ hd₀ hdisc₀)
  refine ⟨fun x => e ⁻¹' U (ed x), fun x => ⟨(hU (ed x)).1.preimage e.continuous, ?_⟩, ?_⟩
  · have heD : e ⁻¹' D₀ = D := by ext; simp [D₀]
    change e ⁻¹' U (ed x) ∩ D = _
    calc
      _ = e ⁻¹' (U (ed x) ∩ D₀) := by rw [preimage_inter, heD]
      _ = {x.val} := by
        rw [(hU (ed x)).2]
        ext y
        simp [ed, e.injective.eq_iff]
  · intro x y hxy
    exact (hp (ed.injective.ne hxy)).preimage e

end OMA.R_mo_251509_R1
