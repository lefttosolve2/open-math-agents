import OMAStatements.S_mo_447606
import Mathlib

open MeasureTheory

namespace OMA.Aux447606

/-- The real line with the discrete topology. -/
structure DR where
  val : ℝ

instance : TopologicalSpace DR := ⊥
instance : DiscreteTopology DR := ⟨rfl⟩
instance : MeasurableSpace DR := ⊤
instance : DiscreteMeasurableSpace DR := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem count_regular : (Measure.count : Measure DR).Regular where
  lt_top_of_isCompact K hK := by
    rw [Measure.count_apply_lt_top]
    exact hK.finite_of_discrete
  outerRegular A _ r hr := ⟨A, subset_rfl, isOpen_discrete A, hr⟩
  innerRegular U _ r hr := by
    by_cases hf : U.Finite
    · exact ⟨U, subset_rfl, hf.isCompact, hr⟩
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hr)
      obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hf n
      refine ⟨↑t, ht, t.finite_toSet.isCompact, ?_⟩
      rw [Measure.count_apply_finset, htc]
      exact hn

theorem not_countable : ¬ Countable DR := by
  intro hc
  have : Countable ℝ := Function.Injective.countable (f := DR.mk) (fun a b hab => by injection hab)
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr this)

end OMA.Aux447606

open OMA.Aux447606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447606.main) := by
  intro h
  have hreg := h DR ℝ Measure.count volume count_regular inferInstance
  let D : Set (DR × ℝ) := {p | p.1.val = p.2}
  have hDc : IsClosed D :=
    isClosed_eq (continuous_of_discreteTopology.comp continuous_fst) continuous_snd
  have hDm : MeasurableSet D := hDc.measurableSet
  have hD0 : (Measure.count.prod volume) D = 0 := by
    rw [Measure.prod_apply hDm]
    have hsec : ∀ x : DR, Prod.mk x ⁻¹' D = {x.val} := by
      intro x; ext y; simp [D, eq_comm]
    simp [hsec]
  obtain ⟨U, hDU, hUo, hU⟩ := hreg.outerRegular hDm 1 (by rw [hD0]; exact zero_lt_one)
  have hUm : MeasurableSet U := hUo.measurableSet
  rw [Measure.prod_apply hUm, lintegral_count] at hU
  have hne : ∑' x : DR, volume (Prod.mk x ⁻¹' U) ≠ ⊤ := (hU.trans ENNReal.one_lt_top).ne
  have hc := Summable.countable_support_ennreal hne
  have hsupp : Function.support (fun x : DR => volume (Prod.mk x ⁻¹' U)) = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    have hopen : IsOpen (Prod.mk x ⁻¹' U) := hUo.preimage (Continuous.prodMk_right x)
    have hmem : x.val ∈ Prod.mk x ⁻¹' U := hDU (show (x, x.val) ∈ D from rfl)
    exact (hopen.measure_pos volume ⟨_, hmem⟩).ne'
  rw [hsupp, Set.countable_univ_iff] at hc
  exact not_countable hc
