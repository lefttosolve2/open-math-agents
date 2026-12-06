import OMAStatements.S_mo_429948
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_429948.main := by
  intro q hq
  let U : ℕ → Set ℝ := fun n =>
    ⋃ i : ℕ,
      Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
        ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
  change IsGδ (⋂ n, U n) ∧ volume (⋂ n, U n) = 0 ∧ Dense ((⋂ n, U n) \ Set.range ((↑) : ℚ → ℝ))
  have hU_open : ∀ n, IsOpen (U n) := fun n => isOpen_iUnion fun _ => isOpen_Ioo
  refine ⟨?_, ?_, ?_⟩
  · exact IsGδ.iInter_of_isOpen hU_open
  · have h_bound : ∀ n : ℕ, volume (⋂ m, U m) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      intro n
      calc
        volume (⋂ m, U m) ≤ volume (U n) := measure_mono (Set.iInter_subset U n)
        _ ≤ ∑' i : ℕ,
              volume
                (Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
                  ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))) :=
          measure_iUnion_le _
        _ = ∑' i : ℕ, ENNReal.ofReal ((1 / ((n : ℝ) + 1)) * (1 / 2 : ℝ) ^ (i + 1)) := by
          refine tsum_congr fun i => ?_
          rw [Real.volume_Ioo]
          congr 1
          rw [one_div_pow]
          field_simp
          ring
        _ = ENNReal.ofReal (∑' i : ℕ, (1 / ((n : ℝ) + 1)) * (1 / 2 : ℝ) ^ (i + 1)) := by
          symm
          refine ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) ?_
          exact (summable_geometric_two.comp_injective Nat.succ_injective).mul_left _
        _ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          congr 1
          rw [tsum_mul_left]
          have hgeom : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = 1 := by
            simp only [pow_succ']
            rw [tsum_mul_left, tsum_geometric_two]
            norm_num
          rw [hgeom, mul_one]
    have h_tendsto :
        Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
          Filter.atTop (nhds 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have hle0 : volume (⋂ m, U m) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds h_tendsto h_bound
    exact le_zero_iff.mp hle0
  · have h_eq : (⋂ n, U n) \ Set.range ((↑) : ℚ → ℝ) = ⋂ n : ℕ, (U n ∩ {(q n : ℝ)}ᶜ) := by
      ext x
      simp only [Set.mem_diff, Set.mem_iInter, Set.mem_range, not_exists, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxU, hxq⟩ n
        exact ⟨hxU n, Ne.symm (hxq (q n))⟩
      · intro h
        refine ⟨fun n => (h n).1, fun r => ?_⟩
        rcases hq r with ⟨n, rfl⟩
        exact Ne.symm (h n).2
    rw [h_eq]
    refine dense_iInter_of_isOpen_nat (fun n => (hU_open n).inter isOpen_compl_singleton) ?_
    intro n
    have hU_dense : Dense (U n) := by
      refine Rat.denseRange_cast.mono ?_
      rintro x ⟨r, rfl⟩
      rcases hq r with ⟨i, rfl⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have hpos : (0 : ℝ) < 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)) := by positivity
      exact ⟨by linarith, by linarith⟩
    have hc_dense : Dense ({(q n : ℝ)}ᶜ : Set ℝ) := dense_compl_singleton (q n : ℝ)
    exact hU_dense.inter_of_isOpen_left hc_dense (hU_open n)
