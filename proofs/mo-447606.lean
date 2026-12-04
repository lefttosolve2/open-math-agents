import OMAStatements.S_mo_447606

open MeasureTheory Set
open scoped ENNReal Topology
namespace D7Radon

lemma discrete_count_regular {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [MeasurableSpace X] [BorelSpace X] : (Measure.count : Measure X).Regular := by
  classical
  have hfin : IsFiniteMeasureOnCompacts (Measure.count : Measure X) :=
    ⟨fun K hK => Measure.count_apply_lt_top.mpr (isCompact_iff_finite.mp hK)⟩
  have hout : (Measure.count : Measure X).OuterRegular :=
    ⟨fun A hA r hr => ⟨_, Subset.rfl, isOpen_discrete _, hr⟩⟩
  refine { toIsFiniteMeasureOnCompacts := hfin, toOuterRegular := hout, innerRegular := ?_ }
  intro U hU r hr
  by_cases hf : U.Finite
  · exact ⟨U, Subset.rfl, hf.isCompact, hr⟩
  · have hinf : U.Infinite := hf
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hr)
    obtain ⟨K, hKU, hKn⟩ := hinf.exists_subset_card_eq n
    refine ⟨(K : Set X), hKU, K.finite_toSet.isCompact, ?_⟩
    simpa only [Measure.count_apply_finset, hKn] using hn

lemma finite_open_implies_countable {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [T1Space X]
    (U : Set (X × ℝ)) (hU : IsOpen U) (hcover : (univ : Set X) ×ˢ {(0:ℝ)} ⊆ U)
    (hf : (Measure.count.prod (volume : Measure ℝ)) U ≠ ∞) : (univ : Set X).Countable := by
  have hpos (x : X) : 0 < volume (Prod.mk x ⁻¹' U) := by
    apply (hU.preimage (continuous_const.prodMk continuous_id)).measure_pos volume
    exact ⟨0, hcover ⟨mem_univ x, mem_singleton 0⟩⟩
  rw [Measure.prod_apply hU.measurableSet, lintegral_count] at hf
  have hs := Summable.countable_support_ennreal hf
  have he : Function.support (fun x : X => (volume : Measure ℝ) (Prod.mk x ⁻¹' U)) = univ := by
    ext x
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (hpos x).ne'
  rwa [he] at hs

structure Disc where
  val : ℝ

instance : TopologicalSpace Disc := ⊥
instance : DiscreteTopology Disc := ⟨rfl⟩
instance : MeasurableSpace Disc := ⊤
instance : BorelSpace Disc := ⟨borel_eq_top_of_discrete.symm⟩

lemma whole : ¬ (type_of% @OMA.S_mo_447606.main) := by
  intro hmain
  letI : (Measure.count : Measure Disc).Regular := discrete_count_regular
  have hout := hmain Disc ℝ (Measure.count : Measure Disc) volume inferInstance inferInstance
  letI := hout
  let E : Set (Disc × ℝ) := (univ : Set Disc) ×ˢ {(0:ℝ)}
  have hE : MeasurableSet E := MeasurableSet.univ.prod (measurableSet_singleton 0)
  have hzero : ((Measure.count : Measure Disc).prod volume) E = 0 := by
    simp only [E, Measure.prod_prod, measure_singleton, mul_zero]
  obtain ⟨U, hEU, hU, hμU⟩ := Measure.OuterRegular.outerRegular (μ :=
      (Measure.count : Measure Disc).prod volume) hE (r := 1) (by simp [hzero])
  have hc := finite_open_implies_countable U hU hEU (ne_top_of_lt hμU)
  have him := hc.image Disc.val
  have hrange : Disc.val '' (univ : Set Disc) = (univ : Set ℝ) := by
    ext r
    constructor
    · intro h; exact mem_univ r
    · intro h; exact ⟨⟨r⟩, mem_univ _, rfl⟩
  rw [hrange] at him
  exact Set.not_countable_univ him

end D7Radon

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447606.main) := D7Radon.whole
