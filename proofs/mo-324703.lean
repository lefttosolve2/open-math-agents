import OMAStatements.S_mo_324703
import Mathlib

/-!
Pushing a finite sum of Diracs forward by a projection gives the sum of the projected Diracs.
Conversely, if the marginals are empirical, the coupling gives zero mass outside the finite
product of sample values, so it is the sum of its point masses on that finite set.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_324703.main := by
  classical
  intro X Y _ _ _ _ n m _ _ x y γ
  have M1 : ∀ w : X × Y → ENNReal,
      (∑ z ∈ OMA.S_mo_324703.sampleValues x ×ˢ OMA.S_mo_324703.sampleValues y,
        w z • Measure.dirac z).map Prod.fst =
      ∑ z ∈ OMA.S_mo_324703.sampleValues x ×ˢ OMA.S_mo_324703.sampleValues y,
        w z • Measure.dirac z.1 := by
    intro w
    rw [← Measure.mapₗ_apply_of_measurable measurable_fst, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, Measure.mapₗ_apply_of_measurable measurable_fst,
      Measure.map_dirac' measurable_fst]
  have M2 : ∀ w : X × Y → ENNReal,
      (∑ z ∈ OMA.S_mo_324703.sampleValues x ×ˢ OMA.S_mo_324703.sampleValues y,
        w z • Measure.dirac z).map Prod.snd =
      ∑ z ∈ OMA.S_mo_324703.sampleValues x ×ˢ OMA.S_mo_324703.sampleValues y,
        w z • Measure.dirac z.2 := by
    intro w
    rw [← Measure.mapₗ_apply_of_measurable measurable_snd, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, Measure.mapₗ_apply_of_measurable measurable_snd,
      Measure.map_dirac' measurable_snd]
  constructor
  · rintro ⟨hx, hy⟩
    have hnull1 : γ (Prod.fst ⁻¹' (↑(OMA.S_mo_324703.sampleValues x) : Set X)ᶜ) = 0 := by
      have hB : MeasurableSet ((↑(OMA.S_mo_324703.sampleValues x) : Set X)ᶜ) :=
        (Finset.measurableSet _).compl
      rw [← Measure.map_apply measurable_fst hB, hx]
      simp only [OMA.S_mo_324703.empirical, Measure.smul_apply, Measure.finsetSum_apply,
        Measure.dirac_apply' _ hB, smul_eq_mul]
      rw [Finset.sum_eq_zero, mul_zero]
      intro i _
      apply Set.indicator_of_notMem
      simp [OMA.S_mo_324703.sampleValues]
    have hnull2 : γ (Prod.snd ⁻¹' (↑(OMA.S_mo_324703.sampleValues y) : Set Y)ᶜ) = 0 := by
      have hB : MeasurableSet ((↑(OMA.S_mo_324703.sampleValues y) : Set Y)ᶜ) :=
        (Finset.measurableSet _).compl
      rw [← Measure.map_apply measurable_snd hB, hy]
      simp only [OMA.S_mo_324703.empirical, Measure.smul_apply, Measure.finsetSum_apply,
        Measure.dirac_apply' _ hB, smul_eq_mul]
      rw [Finset.sum_eq_zero, mul_zero]
      intro i _
      apply Set.indicator_of_notMem
      simp [OMA.S_mo_324703.sampleValues]
    have hae : ∀ᵐ z ∂γ, z ∈ (↑(OMA.S_mo_324703.sampleValues x ×ˢ
        OMA.S_mo_324703.sampleValues y) : Set (X × Y)) := by
      rw [ae_iff]
      refine measure_mono_null ?_ (measure_union_null hnull1 hnull2)
      intro z hz
      by_contra h
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, not_or,
        not_not] at h
      exact hz (Finset.mem_coe.2 (Finset.mem_product.2 h))
    have hγ : γ = ∑ z ∈ OMA.S_mo_324703.sampleValues x ×ˢ OMA.S_mo_324703.sampleValues y,
        γ {z} • Measure.dirac z := by
      ext A hA
      rw [Measure.finsetSum_apply]
      calc γ A = γ.restrict (↑(OMA.S_mo_324703.sampleValues x ×ˢ
            OMA.S_mo_324703.sampleValues y) : Set (X × Y)) A := by
              rw [Measure.restrict_eq_self_of_ae_mem hae]
        _ = _ := by
          rw [Measure.restrict_apply hA]
          have hfilt : A ∩ (↑(OMA.S_mo_324703.sampleValues x ×ˢ
              OMA.S_mo_324703.sampleValues y) : Set (X × Y)) =
              ↑((OMA.S_mo_324703.sampleValues x ×ˢ
                OMA.S_mo_324703.sampleValues y).filter (· ∈ A)) := by
            ext z
            simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
            exact and_comm
          rw [hfilt, ← sum_measure_singleton, Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
          by_cases hz : z ∈ A <;> simp [hz]
    refine ⟨fun z => γ {z}, hγ, ?_, ?_⟩
    · rw [← M1, ← hγ, hx]
    · rw [← M2, ← hγ, hy]
  · rintro ⟨w, hγ, h1, h2⟩
    exact ⟨by rw [hγ, M1, h1], by rw [hγ, M2, h2]⟩
