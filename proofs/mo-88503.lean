import OMAStatements.S_mo_88503
import Mathlib

-- Problem: mo-88503
-- Upstream: https://mathoverflow.net/questions/88503
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_88503

open OMA.S_mo_88503
open MeasureTheory
open scoped ENNReal

lemma component_characterization {V : Type} (G : SimpleGraph V) (s : Set V) :
    (∃ C : G.ConnectedComponent, C.supp = s) ↔
    (G.induce s).Connected ∧ ∀ u ∈ s, ∀ v, v ∉ s → ¬ G.Adj u v := by
  constructor
  · rintro ⟨C, rfl⟩
    refine ⟨C.connected_toSimpleGraph, ?_⟩
    intro u hu v hv ha
    exact hv (C.mem_supp_of_adj_mem_supp hu ha)
  · rintro ⟨hc, hclose⟩
    obtain ⟨a⟩ := hc.nonempty
    refine ⟨G.connectedComponentMk a.val, Set.ext fun v => ?_⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro hr
      have hreach := hr.symm
      clear hr
      rw [SimpleGraph.reachable_eq_reflTransGen] at hreach
      induction hreach with
      | refl => exact a.property
      | tail _ hadj ih =>
        by_contra hn
        exact hclose _ ih _ hn hadj
    · intro hv
      exact (hc.preconnected ⟨v, hv⟩ a).map (SimpleGraph.Embedding.induce s).toHom

lemma component_iff {V : Type} (D : ℝ) (x : V → Plane) (S : Finset V) :
    isComponent D x S ↔
      (geometricGraph D (fun i : ↑S => x i)).Connected ∧
      ∀ j : {j : V // j ∉ S}, x j ∈ avoidance D (fun i : ↑S => x i) := by
  classical
  have hg : (geometricGraph D x).induce (S : Set V) =
      geometricGraph D (fun i : ↑S => x i) := by
    ext u v
    simp only [SimpleGraph.induce_adj, geometricGraph, ne_eq, Subtype.ext_iff]
  rw [isComponent, component_characterization, hg]
  apply and_congr_right
  intro _
  constructor
  · intro h j i
    apply lt_of_not_ge
    intro hd
    apply h i i.property j j.property
    exact ⟨fun he => j.property (he ▸ i.property), hd⟩
  · intro h u hu v hv ha
    exact (not_lt_of_ge ha.2) (h ⟨v, hv⟩ ⟨u, hu⟩)

lemma measurable_graph_pred {V : Type} [Fintype V] (D : ℝ)
    (P : SimpleGraph V → Prop) :
    MeasurableSet {x : V → Plane | P (geometricGraph D x)} := by
  classical
  apply measurableSet_setOfPred.mpr
  have heq (G : SimpleGraph V) :
      Measurable (fun x : V → Plane => geometricGraph D x = G) := by
    have hfun : (fun x : V → Plane => geometricGraph D x = G) =
        (fun x : V → Plane => ∀ i j, (geometricGraph D x).Adj i j ↔ G.Adj i j) := by
      funext x
      apply propext
      constructor
      · rintro rfl i j
        rfl
      · intro h
        exact SimpleGraph.ext (funext fun i => funext fun j => propext (h i j))
    rw [hfun]
    apply Measurable.forall
    intro i
    apply Measurable.forall
    intro j
    apply Measurable.iff _ measurable_const
    apply Measurable.and measurable_const
    exact measurableSet_setOfPred.mp (measurableSet_le
      ((measurable_pi_apply i).dist (measurable_pi_apply j)) measurable_const)
  have hp : (fun x : V → Plane => P (geometricGraph D x)) =
      (fun x : V → Plane => ∃ G : SimpleGraph V, P G ∧ geometricGraph D x = G) := by
    funext x
    apply propext
    constructor
    · exact fun h => ⟨_, h, rfl⟩
    · rintro ⟨G, h, rfl⟩
      exact h
  rw [hp]
  exact Measurable.exists fun G => Measurable.and measurable_const (heq G)

lemma measurable_component {N : ℕ} (D : ℝ) (S : Finset (Fin N)) :
    MeasurableSet {x : Fin N → Plane | isComponent D x S} :=
  measurable_graph_pred D (fun G => ∃ C : G.ConnectedComponent, C.supp = (S : Set (Fin N)))

lemma uniformDisk_probability (R : ℝ) (hR : 0 < R) :
    IsProbabilityMeasure (uniformDisk R) := by
  constructor
  rw [uniformDisk, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Metric.measure_closedBall_pos volume (0 : Plane) hR).ne'
    measure_closedBall_lt_top.ne


lemma component_measure {N : ℕ} (D : ℝ) (S : Finset (Fin N))
    (μ : Measure Plane) [IsFiniteMeasure μ] :
    (Measure.pi (fun _ : Fin N => μ)) {x | isComponent D x S} =
      ∫⁻ y, Set.indicator {y : (↑S : Type) → Plane | (geometricGraph D y).Connected}
        (fun y => μ (avoidance D y) ^ (N - S.card)) y
        ∂Measure.pi (fun _ : (↑S : Type) => μ) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Plane) (fun i => i ∈ S)
  let B : Set ((↑S → Plane) × ({j : Fin N // j ∉ S} → Plane)) :=
    {p | (geometricGraph D p.1).Connected ∧ ∀ j, p.2 j ∈ avoidance D p.1}
  have hA : e ⁻¹' B = {x | isComponent D x S} := by
    ext x
    exact (component_iff D x S).symm
  have hB : MeasurableSet B := by
    have he : e.symm ⁻¹' {x | isComponent D x S} = B := by
      rw [← hA, Set.preimage_preimage]
      simp
    rw [← he]
    exact (measurable_component D S).preimage e.symm.measurable
  have hmp := measurePreserving_piEquivPiSubtypeProd (α := fun _ : Fin N => Plane)
    (fun _ : Fin N => μ) (fun i => i ∈ S)
  rw [← hA, ← Measure.map_apply e.measurable hB, hmp.map_eq, Measure.prod_apply hB]
  rw [show (Subtype.fintype (fun i : Fin N => i ∈ S)) = Finset.Subtype.fintype S from
    Subsingleton.elim _ _]
  refine lintegral_congr (μ := Measure.pi (fun _ : (↑S : Type) => μ))
    (f := fun y => (Measure.pi (fun _ : {j : Fin N // j ∉ S} => μ)) (Prod.mk y ⁻¹' B))
    (g := fun y => Set.indicator {y : (↑S : Type) → Plane | (geometricGraph D y).Connected}
      (fun y => μ (avoidance D y) ^ (N - S.card)) y) ?_
  intro y
  by_cases hc : (geometricGraph D y).Connected
  · rw [Set.indicator_of_mem (show y ∈ {y : ↑S → Plane | (geometricGraph D y).Connected} from hc)]
    have hsec : Prod.mk y ⁻¹' B =
        Set.univ.pi (fun _ : {j : Fin N // j ∉ S} => avoidance D y) := by
      ext z
      simp [B, hc]
    rw [hsec, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  · rw [Set.indicator_of_notMem (show y ∉ {y : ↑S → Plane | (geometricGraph D y).Connected} from hc)]
    have hsec : Prod.mk y ⁻¹' B = ∅ := by
      ext z
      simp [B, hc]
    rw [hsec, measure_empty]

end OMA.Aux_mo_88503

open OMA.S_mo_88503 OMA.Aux_mo_88503
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_88503.main := by
  intro N k R D hR _
  let : IsProbabilityMeasure (uniformDisk R) := uniformDisk_probability R hR
  unfold smallVertexCount
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro S _
    have hmeas : Measurable (Set.indicator {x : Fin N → Plane | isComponent D x S} (1 : (Fin N → Plane) → ℝ≥0∞)) :=
      measurable_const.indicator (measurable_component D S)
    rw [lintegral_const_mul _ hmeas]
    rw [show (∫⁻ x, Set.indicator {x : Fin N → Plane | isComponent D x S} 1 x
      ∂Measure.pi (fun _ : Fin N => uniformDisk R)) =
      (Measure.pi (fun _ : Fin N => uniformDisk R)) {x | isComponent D x S} by
      simpa only [Pi.one_def, one_mul] using
        lintegral_indicator_const (μ := Measure.pi (fun _ : Fin N => uniformDisk R))
          (measurable_component D S) 1]
    rw [component_measure D S (uniformDisk R)]
  · intro S _
    exact measurable_const.mul (measurable_const.indicator (measurable_component D S))
