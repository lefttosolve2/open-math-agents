import OMAStatements.S_mo_447606
import Mathlib

namespace Mo447606

open MeasureTheory

structure DR where
  val : ℝ

instance : TopologicalSpace DR := ⊥
instance : DiscreteTopology DR := ⟨rfl⟩
instance : MeasurableSpace DR := ⊤
instance : BorelSpace DR := ⟨borel_eq_top_of_discrete.symm⟩

theorem count_regular : (Measure.count : Measure DR).Regular := by
  refine { lt_top_of_isCompact := ?_, outerRegular := ?_, innerRegular := ?_ }
  · intro K hK
    exact Measure.count_apply_lt_top.mpr hK.finite_of_discrete
  · intro A _ r hr
    exact ⟨A, subset_rfl, isOpen_discrete A, hr⟩
  · intro U _ r hr
    by_cases hfin : U.Finite
    · exact ⟨U, subset_rfl, hfin.isCompact, hr⟩
    · have hinf : U.Infinite := hfin
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hr)
      obtain ⟨K, hKU, hKcard⟩ := hinf.exists_subset_card_eq n
      refine ⟨(K : Set DR), hKU, K.finite_toSet.isCompact, ?_⟩
      rw [Measure.count_apply_finset, hKcard]
      exact hn

theorem counter : ¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      [LocallyCompactSpace X] [LocallyCompactSpace Y] [T2Space X] [T2Space Y]
      [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
      [BorelSpace (X × Y)]
      (μ : Measure X) (ν : Measure Y) [SFinite ν],
      μ.Regular → ν.Regular → (μ.prod ν).OuterRegular := by
  intro h
  have hreg : ((Measure.count : Measure DR).prod (volume : Measure ℝ)).OuterRegular :=
    h DR ℝ Measure.count volume count_regular inferInstance
  have hcont : Continuous (fun p : DR × ℝ => p.1.val) :=
    (continuous_of_discreteTopology (f := DR.val)).comp continuous_fst
  have hD : MeasurableSet {p : DR × ℝ | p.1.val = p.2} :=
    (isClosed_eq hcont continuous_snd).measurableSet
  have hD0 : ((Measure.count : Measure DR).prod (volume : Measure ℝ))
      {p : DR × ℝ | p.1.val = p.2} = 0 := by
    rw [Measure.prod_apply hD]
    have h0 : ∀ x : DR, volume (Prod.mk x ⁻¹' {p : DR × ℝ | p.1.val = p.2}) = 0 := by
      intro x
      have e : Prod.mk x ⁻¹' {p : DR × ℝ | p.1.val = p.2} = {x.val} := by
        ext y
        simp [eq_comm]
      rw [e]
      exact Real.volume_singleton
    simp [h0]
  obtain ⟨U, hDU, hUo, hUlt⟩ := hreg.outerRegular hD 1 (by rw [hD0]; exact zero_lt_one)
  rw [Measure.prod_apply hUo.measurableSet, lintegral_count] at hUlt
  have hpos : ∀ x : DR, volume (Prod.mk x ⁻¹' U) ≠ 0 := by
    intro x
    have ho : IsOpen (Prod.mk x ⁻¹' U) :=
      hUo.preimage (continuous_const.prodMk continuous_id)
    have hne : (Prod.mk x ⁻¹' U).Nonempty := ⟨x.val, hDU (show x.val = x.val from rfl)⟩
    exact (ho.measure_pos volume hne).ne'
  have hsupp : (Function.support fun x : DR => volume (Prod.mk x ⁻¹' U)) = Set.univ := by
    ext x
    simp [hpos x]
  have hcount := Summable.countable_support_ennreal (ne_top_of_lt hUlt)
  rw [hsupp] at hcount
  have hc : Countable DR := Set.countable_univ_iff.mp hcount
  have hinj : Function.Injective DR.mk := fun a b h => congrArg DR.val h
  have hR : Countable ℝ := hinj.countable
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hR)

end Mo447606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447606.main) := Mo447606.counter
