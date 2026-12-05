import OMAStatements.S_mo_447606

namespace OMA.P_mo_447606

open OMA.S_mo_447606
open MeasureTheory
open scoped ENNReal

private def DiscReal : Type := ℝ

private local instance : TopologicalSpace DiscReal := ⊥

private local instance : DiscreteTopology DiscReal := ⟨rfl⟩

private local instance : MeasurableSpace DiscReal := ⊤

private local instance : BorelSpace DiscReal := ⟨by
  ext s
  have htop : borel DiscReal = ⊤ := by
    rw [eq_top_iff]
    intro t _
    exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete t)
  rw [htop]⟩

private local instance : BorelSpace (DiscReal × ℝ) := ⟨by
  refine le_antisymm ?_ ?_
  · refine sup_le ?_ ?_
    · rintro _ ⟨s, -, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        (continuous_fst.isOpen_preimage s (isOpen_discrete s))
    · rw [BorelSpace.measurable_eq (α := ℝ), borel, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨U, hU, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (continuous_snd.isOpen_preimage U hU)
  · refine MeasurableSpace.generateFrom_le fun W hW => ?_
    obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis ℝ
    have hW_eq : W = ⋃ U ∈ B, {x : DiscReal | U ⊆ Prod.mk x ⁻¹' W} ×ˢ U := by
      ext ⟨x, y⟩
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hxy
        have hopen_slice : IsOpen (Prod.mk x ⁻¹' W) :=
          hW.preimage (continuous_const.prodMk continuous_id)
        obtain ⟨U, hUB, hyU, hUsub⟩ := hB_basis.isOpen_iff.mp hopen_slice y hxy
        exact ⟨U, hUB, hUsub, hyU⟩
      · rintro ⟨U, _, hUsub, hyU⟩
        exact hUsub hyU
    rw [hW_eq]
    refine MeasurableSet.biUnion hB_count fun U hUB => ?_
    have hU_open : IsOpen U := hB_basis.isOpen hUB
    exact MeasurableSet.prod trivial hU_open.measurableSet⟩

private lemma count_regular_discReal : (Measure.count : Measure DiscReal).Regular := by
  have hfin : IsFiniteMeasureOnCompacts (Measure.count : Measure DiscReal) := by
    refine ⟨fun K hK => ?_⟩
    have hK_fin : K.Finite := hK.finite_of_discrete
    rw [Measure.count_apply_finite K hK_fin]
    exact ENNReal.natCast_lt_top _
  have houter : (Measure.count : Measure DiscReal).OuterRegular := by
    refine ⟨fun A _ r hr => ⟨A, Set.Subset.rfl, isOpen_discrete A, hr⟩⟩
  have hinner : (Measure.count : Measure DiscReal).InnerRegularWRT IsCompact IsOpen := by
    intro U _ r hr
    by_cases hfinU : U.Finite
    · exact ⟨U, Set.Subset.rfl, hfinU.isCompact, hr⟩
    · have hinfU : U.Infinite := hfinU
      have hr_ne : r ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hr le_top)
      obtain ⟨n, hn⟩ := exists_nat_gt r.toReal
      obtain ⟨F, hFU, hFcard⟩ := hinfU.exists_subset_card_eq n
      refine ⟨(F : Set DiscReal), hFU, F.finite_toSet.isCompact, ?_⟩
      rw [Measure.count_apply_finset, hFcard]
      calc r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr_ne).symm
        _ < ENNReal.ofReal (n : ℝ) :=
            (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hn)).mpr hn
        _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
  exact @Measure.Regular.mk _ _ _ _ hfin houter hinner

theorem disproof : ¬ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      [LocallyCompactSpace X] [LocallyCompactSpace Y] [T2Space X] [T2Space Y]
      [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
      [BorelSpace (X × Y)]
      (μ : Measure X) (ν : Measure Y) [SFinite ν],
      μ.Regular → ν.Regular → (μ.prod ν).OuterRegular) := by
  intro h
  have houter := h DiscReal ℝ Measure.count volume count_regular_discReal inferInstance
  let Δ : Set (DiscReal × ℝ) := {p | (p.1 : ℝ) = p.2}
  have hΔ_closed : IsClosed Δ := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨x, y⟩ hxy
    have hne : (x : ℝ) ≠ y := hxy
    let r : ℝ := x
    refine ⟨({x} : Set DiscReal) ×ˢ (({r} : Set ℝ)ᶜ), ?_,
      (isOpen_discrete _).prod isClosed_singleton.isOpen_compl, ⟨rfl, hne.symm⟩⟩
    rintro ⟨a, b⟩ ⟨ha, hb⟩ heq
    rw [Set.mem_singleton_iff] at ha
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hb
    exact hb (heq.symm.trans (congrArg (fun z : DiscReal => (z : ℝ)) ha))
  have hΔ_meas : MeasurableSet Δ := hΔ_closed.measurableSet
  have hprod_Δ : (Measure.count.prod (volume : Measure ℝ)) Δ = 0 := by
    rw [Measure.prod_apply hΔ_meas]
    have hslice : ∀ x : DiscReal, volume (Prod.mk x ⁻¹' Δ) = 0 := by
      intro x
      let r : ℝ := x
      have heq : Prod.mk x ⁻¹' Δ = ({r} : Set ℝ) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Δ, r]
        exact eq_comm
      rw [heq, Real.volume_singleton]
    simp [hslice]
  have hlt1 : (Measure.count.prod (volume : Measure ℝ)) Δ < 1 := by
    rw [hprod_Δ]; exact zero_lt_one
  obtain ⟨W, hΔW, hW_open, hW_lt⟩ :=
    houter.outerRegular hΔ_meas 1 hlt1
  have hW_pos : ∀ x : DiscReal, 0 < volume (Prod.mk x ⁻¹' W) := by
    intro x
    have hopen_slice : IsOpen (Prod.mk x ⁻¹' W) :=
      hW_open.preimage (continuous_const.prodMk continuous_id)
    have hx_mem : (x : ℝ) ∈ Prod.mk x ⁻¹' W := hΔW rfl
    exact hopen_slice.measure_pos volume ⟨(x : ℝ), hx_mem⟩
  have htsum_eq : ∑' x : DiscReal, volume (Prod.mk x ⁻¹' W) =
      (Measure.count.prod (volume : Measure ℝ)) W := by
    rw [Measure.prod_apply hW_open.measurableSet, lintegral_count]
  have htsum_lt : ∑' x : DiscReal, volume (Prod.mk x ⁻¹' W) < 1 := htsum_eq ▸ hW_lt
  let S : ℕ → Set DiscReal := fun n => {x : DiscReal | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ volume (Prod.mk x ⁻¹' W)}
  have hunion : (⋃ n : ℕ, S n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S]
    have hpos := hW_pos x
    by_cases htop : volume (Prod.mk x ⁻¹' W) = ⊤
    · exact ⟨0, by simp [htop]⟩
    · have hreal_pos : 0 < (volume (Prod.mk x ⁻¹' W)).toReal :=
        ENNReal.toReal_pos hpos.ne' htop
      obtain ⟨n, hn⟩ := exists_nat_gt (volume (Prod.mk x ⁻¹' W)).toReal⁻¹
      refine ⟨n, ?_⟩
      have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (volume (Prod.mk x ⁻¹' W)).toReal := by
        have h1 : (volume (Prod.mk x ⁻¹' W)).toReal⁻¹ < ((n + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        exact (inv_le_comm₀ (by positivity) hreal_pos).mpr h1.le
      rw [← ENNReal.ofReal_toReal htop]
      calc ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
          = ENNReal.ofReal ((n + 1 : ℕ) : ℝ)⁻¹ := by
            rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (volume (Prod.mk x ⁻¹' W)).toReal := ENNReal.ofReal_le_ofReal hinv
  have hex_inf : ∃ n : ℕ, (S n).Infinite := by
    by_contra hall
    push Not at hall
    have hcount_each : ∀ n : ℕ, (S n).Countable := fun n => (hall n).countable
    have hcount_univ : (Set.univ : Set DiscReal).Countable := by
      rw [← hunion]
      exact Set.countable_iUnion hcount_each
    have hcount_R : Countable ℝ := Set.countable_univ_iff.mp hcount_univ
    have hle : Cardinal.mk ℝ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcount_R
    rw [Cardinal.mk_real] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  rcases hex_inf with ⟨n, hn_inf⟩
  obtain ⟨F, hFS, hFcard⟩ := hn_inf.exists_subset_card_eq (n + 2)
  have hsum_le : ∑ x ∈ F, volume (Prod.mk x ⁻¹' W) ≤ ∑' x : DiscReal, volume (Prod.mk x ⁻¹' W) :=
    ENNReal.sum_le_tsum F
  have hsum_ge : (1 : ℝ≥0∞) ≤ ∑ x ∈ F, volume (Prod.mk x ⁻¹' W) := by
    calc (1 : ℝ≥0∞)
        = ((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
          (ENNReal.mul_inv_cancel (by simp) (by simp)).symm
      _ ≤ ((n + 2 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr
          norm_num
      _ = ∑ _x ∈ F, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_const, hFcard, nsmul_eq_mul]
      _ ≤ ∑ x ∈ F, volume (Prod.mk x ⁻¹' W) :=
          Finset.sum_le_sum fun x hx => hFS hx
  exact not_lt_of_ge (hsum_ge.trans hsum_le) htsum_lt

end OMA.P_mo_447606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447606.main) := OMA.P_mo_447606.disproof
