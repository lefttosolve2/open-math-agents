import OMAStatements.S_mo_447606

namespace OMA.X_mo_447606
open OMA.S_mo_447606 MeasureTheory Measure Topology Set
open scoped ENNReal

def Xd : Type := ℝ
instance : TopologicalSpace Xd := ⊥
instance : DiscreteTopology Xd := ⟨rfl⟩
instance : MeasurableSpace Xd := ⊤
instance : BorelSpace Xd := ⟨(borel_eq_top_of_discrete).symm⟩
def toR : Xd → ℝ := id

theorem meas_Xd {β : Type} [MeasurableSpace β] (f : Xd → β) : Measurable f := measurable_from_top

instance : IsFiniteMeasureOnCompacts (count : Measure Xd) :=
  ⟨fun K hK => count_apply_lt_top.2 hK.finite_of_discrete⟩

instance : OuterRegular (count : Measure Xd) :=
  ⟨fun A _ r hr => ⟨A, subset_rfl, isOpen_discrete A, hr⟩⟩

theorem count_regular : (count : Measure Xd).Regular := by
  refine { innerRegular := ?_ }
  intro U _ r hr
  by_cases hU : U.Finite
  · exact ⟨U, subset_rfl, hU.isCompact, hr⟩
  · have hrt : r ≠ ∞ := (hr.trans_le le_top).ne
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hrt
    obtain ⟨t, htU, htc⟩ := Set.Infinite.exists_subset_card_eq hU n
    refine ⟨t, htU, t.finite_toSet.isCompact, ?_⟩
    rw [count_apply_finset, htc]; exact hn

theorem X_main : ¬ (type_of% @OMA.S_mo_447606.main) := by
  intro h
  have H := h Xd ℝ (count : Measure Xd) (volume : Measure ℝ) count_regular inferInstance
  set D : Set (Xd × ℝ) := {p | toR p.1 = p.2}
  have hD : MeasurableSet D :=
    measurableSet_eq_fun ((meas_Xd toR).comp measurable_fst) measurable_snd
  have hD0 : (count.prod volume) D = 0 := by
    rw [Measure.prod_apply hD]
    have : ∀ x : Xd, (volume : Measure ℝ) (Prod.mk x ⁻¹' D) = 0 := by
      intro x
      have e : Prod.mk x ⁻¹' D = {toR x} := by
        ext y; simp [D, eq_comm]
      rw [e, Real.volume_singleton]
    simp [this]
  obtain ⟨U, hDU, hUo, hUlt⟩ := H.outerRegular hD 1 (by rw [hD0]; exact zero_lt_one)
  rw [Measure.prod_apply hUo.measurableSet, lintegral_count' (meas_Xd _)] at hUlt
  have hpos : ∀ x : Xd, (volume : Measure ℝ) (Prod.mk x ⁻¹' U) ≠ 0 := by
    intro x
    apply IsOpen.measure_ne_zero
    · exact hUo.preimage (Continuous.prodMk_right x)
    · exact ⟨toR x, hDU (show toR (x, toR x).1 = (x, toR x).2 from rfl)⟩
  have hc := Summable.countable_support_ennreal (hUlt.trans_le le_top).ne
  have hs : Function.support (fun x : Xd => (volume : Measure ℝ) (Prod.mk x ⁻¹' U)) = univ := by
    ext x; simp [hpos x]
  rw [hs] at hc
  exact Cardinal.not_countable_real hc

end OMA.X_mo_447606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447606.main) := OMA.X_mo_447606.X_main
