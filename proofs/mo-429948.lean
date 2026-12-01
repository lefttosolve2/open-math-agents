import OMAStatements.S_mo_429948

namespace OMA.W_mo_429948
end OMA.W_mo_429948

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_429948.main := by
  intro q hq G
  have hpos : ∀ (i n : ℕ), (0:ℝ) < 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)) := by
    intro i n; positivity
  have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ G := by
    rintro _ ⟨r, rfl⟩
    obtain ⟨i, rfl⟩ := hq r
    refine Set.mem_iInter.2 fun n => Set.mem_iUnion.2 ⟨i, ?_, ?_⟩
    · linarith [hpos i n]
    · linarith [hpos i n]
  have hG : IsGδ G := IsGδ.iInter_of_isOpen fun n => isOpen_iUnion fun i => isOpen_Ioo
  have hn : ∀ n : ℕ, volume G ≤ ENNReal.ofReal (1 / ((n:ℝ) + 1)) := by
    intro n
    calc volume G ≤ volume (⋃ i : ℕ,
            Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
              ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))) :=
          measure_mono (Set.iInter_subset _ n)
      _ ≤ ∑' i : ℕ, volume (Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
              ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))) := measure_iUnion_le _
      _ = ∑' i : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ i * (1 / (2 * ((n:ℝ) + 1)))) := by
          congr 1; funext i
          rw [Real.volume_Ioo]; congr 1
          rw [one_div_pow]; field_simp; ring
      _ = ENNReal.ofReal (∑' i : ℕ, (1 / 2 : ℝ) ^ i * (1 / (2 * ((n:ℝ) + 1)))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
            (summable_geometric_two.mul_right _)).symm
      _ = ENNReal.ofReal (1 / ((n:ℝ) + 1)) := by
          rw [tsum_mul_right, tsum_geometric_two]; congr 1; field_simp
  have hvol : volume G = 0 := by
    have ht : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n:ℝ) + 1))) Filter.atTop
        (nhds 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    exact le_antisymm (ge_of_tendsto' ht hn) bot_le
  refine ⟨hG, hvol, ?_⟩
  have hd : Dense G := Rat.denseRange_cast.mono hsub
  have hc : (Set.range ((↑) : ℚ → ℝ)).Countable := Set.countable_range _
  rw [Set.sdiff_eq]
  exact Dense.inter_of_Gδ hG hc.isGδ_compl hd (hc.dense_compl ℝ)
