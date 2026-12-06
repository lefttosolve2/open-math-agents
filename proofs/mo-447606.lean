import OMAStatements.S_mo_447606

/-!
# Disproof of OMA.S_mo_447606.main

Refutes outer regularity of the product of two regular Borel measures on locally compact
Hausdorff spaces by taking `X = ℝ` with the discrete topology and counting measure `μ`,
and `Y = ℝ` with the usual topology and Lebesgue measure `ν`. The diagonal `Δ` has
product measure `0`, whereas every open superset `U ⊇ Δ` satisfies `(μ.prod ν) U = ⊤`.
-/

namespace OMA.P_mo_447606

open OMA.S_mo_447606 MeasureTheory
open scoped ENNReal

private def DiscR : Type := ℝ
private def toReal : DiscR → ℝ := id

local instance : TopologicalSpace DiscR := ⊥
local instance : DiscreteTopology DiscR := ⟨rfl⟩
local instance : MeasurableSpace DiscR := borel DiscR
local instance : BorelSpace DiscR := ⟨rfl⟩

private lemma discR_measurableSet (s : Set DiscR) : MeasurableSet s :=
  (isOpen_discrete s).measurableSet

private lemma count_regular : (Measure.count : Measure DiscR).Regular := by
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure DiscR) :=
    ⟨fun K hK => by
      have hfin : K.Finite := by
        obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x : DiscR => ({x} : Set DiscR))
          (fun x => isOpen_discrete {x})
          (fun x _ => Set.mem_iUnion.mpr ⟨x, Set.mem_singleton x⟩)
        exact (F.finite_toSet.biUnion fun _ _ => Set.finite_singleton _).subset hF
      rw [Measure.count_apply_finite K hfin]
      exact ENNReal.coe_lt_top⟩
  have : (Measure.count : Measure DiscR).OuterRegular :=
    ⟨fun A _ r hr => ⟨A, Set.Subset.rfl, isOpen_discrete A, hr⟩⟩
  refine ⟨fun U _ r hr => ?_⟩
  by_cases hfin : U.Finite
  · exact ⟨U, Set.Subset.rfl, hfin.isCompact, hr⟩
  · have hinf : U.Infinite := hfin
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hr.ne_top
    obtain ⟨F, hFU, hFcard⟩ := hinf.exists_subset_card_eq n
    refine ⟨(F : Set DiscR), hFU, F.finite_toSet.isCompact, ?_⟩
    rw [Measure.count_apply_finset, hFcard]
    exact hn

private lemma diag_measurable :
    MeasurableSet ({p : DiscR × ℝ | toReal p.1 = p.2}) := by
  have hc1 : Continuous (fun p : DiscR × ℝ => toReal p.1) :=
    (continuous_of_discreteTopology (f := toReal)).comp continuous_fst
  have hc2 : Continuous (fun p : DiscR × ℝ => p.2) := continuous_snd
  exact (isClosed_eq hc1 hc2).measurableSet

private lemma prod_diag_eq_zero :
    ((Measure.count : Measure DiscR).prod (volume : Measure ℝ))
      {p : DiscR × ℝ | toReal p.1 = p.2} = 0 := by
  rw [Measure.prod_apply diag_measurable]
  have hpre : ∀ x : DiscR,
      Prod.mk x ⁻¹' {p : DiscR × ℝ | toReal p.1 = p.2} = {toReal x} := by
    intro x
    ext y
    change toReal x = y ↔ y = toReal x
    exact eq_comm
  simp [hpre]

private lemma prod_open_superset_eq_top {U : Set (DiscR × ℝ)} (hUopen : IsOpen U)
    (hΔ : {p : DiscR × ℝ | toReal p.1 = p.2} ⊆ U) :
    ((Measure.count : Measure DiscR).prod (volume : Measure ℝ)) U = ⊤ := by
  rw [Measure.prod_apply hUopen.measurableSet]
  let ν : Measure ℝ := volume
  let S : ℕ → Set DiscR := fun n =>
    {x : DiscR | ((n : ℝ≥0∞))⁻¹ ≤ ν (Prod.mk x ⁻¹' U)}
  have huniv : (⋃ n : ℕ, S n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_ofPred_eq]
    have hslice_open : IsOpen (Prod.mk x ⁻¹' U) :=
      hUopen.preimage (continuous_const.prodMk continuous_id)
    have hslice_ne : (Prod.mk x ⁻¹' U).Nonempty :=
      ⟨toReal x, hΔ (rfl : toReal x = toReal x)⟩
    have hpos : 0 < ν (Prod.mk x ⁻¹' U) := hslice_open.measure_pos ν hslice_ne
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hpos)
    exact ⟨n, hn.le⟩
  have hex_inf : ∃ n : ℕ, (S n).Infinite := by
    by_contra hnone
    push Not at hnone
    have hcnt : ∀ n : ℕ, (S n).Countable := fun n => (hnone n).countable
    have huniv_cnt : (Set.univ : Set DiscR).Countable := by
      rw [← huniv]
      exact Set.countable_iUnion hcnt
    have hunc : Uncountable DiscR := inferInstanceAs (Uncountable ℝ)
    exact hunc.not_countable (Set.countable_univ_iff.mp huniv_cnt)
  obtain ⟨n, hn_inf⟩ := hex_inf
  have hS_meas : MeasurableSet (S n) := discR_measurableSet (S n)
  have hge_top : (⊤ : ℝ≥0∞) ≤ ∫⁻ x, ν (Prod.mk x ⁻¹' U) ∂(Measure.count : Measure DiscR) := by
    calc (⊤ : ℝ≥0∞) = ((n : ℝ≥0∞))⁻¹ * (Measure.count : Measure DiscR) (S n) := by
          rw [Measure.count_apply_infinite hn_inf,
            ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))]
      _ = ∫⁻ _ in S n, ((n : ℝ≥0∞))⁻¹ ∂(Measure.count : Measure DiscR) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in S n, ν (Prod.mk x ⁻¹' U) ∂(Measure.count : Measure DiscR) := by
          refine setLIntegral_mono' hS_meas fun x hx => hx
      _ ≤ ∫⁻ x, ν (Prod.mk x ⁻¹' U) ∂(Measure.count : Measure DiscR) :=
          setLIntegral_le_lintegral _ _
  exact top_le_iff.mp hge_top

theorem main :
    ¬ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
        [LocallyCompactSpace X] [LocallyCompactSpace Y] [T2Space X] [T2Space Y]
        [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
        [BorelSpace (X × Y)]
        (μ : Measure X) (ν : Measure Y) [SFinite ν],
        μ.Regular → ν.Regular → (μ.prod ν).OuterRegular) := by
  intro h
  have houter : ((Measure.count : Measure DiscR).prod (volume : Measure ℝ)).OuterRegular :=
    h DiscR ℝ (Measure.count : Measure DiscR) (volume : Measure ℝ) count_regular inferInstance
  obtain ⟨U, hΔ, hUopen, hUlt⟩ :=
    houter.outerRegular diag_measurable (1 : ℝ≥0∞) (by rw [prod_diag_eq_zero]; exact zero_lt_one)
  rw [prod_open_superset_eq_top hUopen hΔ] at hUlt
  exact not_top_lt hUlt

end OMA.P_mo_447606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447606.main) :=
  OMA.P_mo_447606.main
