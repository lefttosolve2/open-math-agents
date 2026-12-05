import OMAStatements.S_mo_447606

open MeasureTheory Set
open scoped ENNReal

private theorem count_regular {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [MeasurableSpace X] [BorelSpace X] : (Measure.count : Measure X).Regular where
  lt_top_of_isCompact _ h := Measure.count_apply_lt_top.mpr h.finite_of_discrete
  outerRegular := by
    intro A _ r hr
    exact ⟨A, subset_rfl, isOpen_discrete _, hr⟩
  innerRegular := by
    intro U _ r hr
    by_cases hf : U.Finite
    · exact ⟨U, subset_rfl, hf.isCompact, hr⟩
    · have hi : U.Infinite := hf
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hr)
      obtain ⟨K, hKU, hK⟩ := hi.exists_subset_card_eq n
      refine ⟨(K : Set X), hKU, K.finite_toSet.isCompact, ?_⟩
      simpa only [Measure.count_apply_finset, hK] using hn

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447606.main) := by
  intro h
  let X := ULift.{0} ℝ
  let : TopologicalSpace X := ⊥
  let : DiscreteTopology X := ⟨rfl⟩
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let μ : Measure X := Measure.count
  let ν : Measure ℝ := volume
  let : SFinite ν := inferInstanceAs (SFinite (volume : Measure ℝ))
  let D : Set (X × ℝ) := {p | p.1.down = p.2}
  have hD : IsClosed D :=
    isClosed_eq ((continuous_of_discreteTopology : Continuous (ULift.down : X → ℝ)).comp
      continuous_fst) continuous_snd
  have hzero : μ.prod ν D = 0 := by
    rw [Measure.prod_apply hD.measurableSet]
    have eq (x : X) : (fun y => (x, y)) ⁻¹' D = {x.down} := by
      ext y
      simp [D, eq_comm]
    simp [eq, ν]
  let : (μ.prod ν).OuterRegular := h X ℝ μ ν count_regular inferInstance
  obtain ⟨U, hDU, hU, hfinite⟩ := D.exists_isOpen_lt_of_lt 1 (hzero.symm ▸ zero_lt_one)
  rw [Measure.prod_apply hU.measurableSet, lintegral_count] at hfinite
  have hcount := Summable.countable_support_ennreal (ne_top_of_lt hfinite)
  have hpos (x : X) : 0 < ν ((fun y => (x, y)) ⁻¹' U) :=
    (hU.preimage (continuous_const.prodMk continuous_id)).measure_pos ν
      ⟨x.down, hDU (show (x, x.down) ∈ D from rfl)⟩
  have hs : (fun x : X => ν ((fun y => (x, y)) ⁻¹' U)).support = Set.univ := by
    ext x
    simp [(hpos x).ne']
  rw [hs, Set.countable_univ_iff] at hcount
  have hinj : Function.Injective (ULift.up : ℝ → X) := fun {_ _} h => ULift.up_inj.mp h
  exact not_countable hinj.countable
