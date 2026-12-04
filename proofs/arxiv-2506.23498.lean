import OMAStatements.S_arxiv_2506_23498

namespace OMA.P_arxiv_2506_23498

open OMA.S_arxiv_2506_23498

theorem solution : ∀ b : ℕ → ℝ, (∀ j, 0 < b j) → Summable b → ∀ ε : ℝ, 0 < ε →
    {m : ℕ | 0 < m ∧ (m : ℝ) * ε ≤ ({j | 1 / (2 * (m : ℝ)) < b j} : Set ℕ).ncard}.Finite := by
  intro b hb hsum ε hε
  have hhas : HasSum b (∑' j, b j) := hsum.hasSum
  have htend := hhas.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 4) (by positivity)
  have htail_lt : (∑' j, b j) - ∑ j ∈ Finset.range N, b j < ε / 4 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq] at h1
    have hle : ∑ j ∈ Finset.range N, b j ≤ ∑' j, b j :=
      hsum.sum_le_tsum (Finset.range N) (fun j _ => le_of_lt (hb j))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at h1
    exact h1
  set M : ℕ := Nat.ceil (2 * (N : ℝ) / ε)
  refine (Set.finite_Iic M).subset fun m hm => ?_
  rcases hm with ⟨hm_pos, hcard⟩
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set S : Set ℕ := {j | 1 / (2 * (m : ℝ)) < b j}
  have hS_fin : S.Finite := by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero (1 / (2 * (m : ℝ))) (by positivity)
    refine (Set.finite_Iio K).subset fun j hj => ?_
    by_contra hge
    simp only [Set.mem_Iio, not_lt] at hge
    have h1 := hK j hge
    rw [Real.dist_eq, sub_zero, abs_of_pos (hb j)] at h1
    exact not_lt.mpr h1.le hj
  set T : Finset ℕ := hS_fin.toFinset
  have hT_card : S.ncard = T.card := by
    rw [Set.ncard_eq_toFinset_card S hS_fin]
  have hT_split : T.card ≤ (Finset.range N).card + (T \ Finset.range N).card := by
    have hsub : T ⊆ Finset.range N ∪ (T \ Finset.range N) := fun j hj => by
      by_cases h : j ∈ Finset.range N
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, h⟩)
    calc T.card ≤ (Finset.range N ∪ (T \ Finset.range N)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range N).card + (T \ Finset.range N).card := Finset.card_union_le _ _
  have hsum_diff : ∑ j ∈ T \ Finset.range N, b j ≤ (∑' j, b j) - ∑ j ∈ Finset.range N, b j := by
    have hdisj : Disjoint (Finset.range N) (T \ Finset.range N) := Finset.disjoint_sdiff
    have hunion := hsum.sum_le_tsum (Finset.range N ∪ (T \ Finset.range N)) (fun j _ => le_of_lt (hb j))
    rw [Finset.sum_union hdisj] at hunion
    linarith
  have hlow : ((T \ Finset.range N).card : ℝ) * (1 / (2 * (m : ℝ))) ≤ ∑ j ∈ T \ Finset.range N, b j := by
    calc ((T \ Finset.range N).card : ℝ) * (1 / (2 * (m : ℝ)))
        = ∑ _j ∈ T \ Finset.range N, (1 / (2 * (m : ℝ))) := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ T \ Finset.range N, b j := Finset.sum_le_sum fun j hj => by
          have hjT : j ∈ T := (Finset.mem_sdiff.mp hj).1
          have hjS : j ∈ S := (hS_fin.mem_toFinset).mp hjT
          exact le_of_lt hjS
  have hdiff_bound : ((T \ Finset.range N).card : ℝ) ≤ (m : ℝ) * ε / 2 := by
    have h1 : ((T \ Finset.range N).card : ℝ) * (1 / (2 * (m : ℝ))) ≤ ε / 4 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity)
    have h3 : ((T \ Finset.range N).card : ℝ) * (1 / (2 * (m : ℝ))) * (2 * (m : ℝ)) =
        ((T \ Finset.range N).card : ℝ) := by
      field_simp [hm_rpos.ne']
    linarith
  have hT_le : (T.card : ℝ) ≤ (N : ℝ) + ((T \ Finset.range N).card : ℝ) := by
    have := hT_split
    rw [Finset.card_range] at this
    exact_mod_cast this
  rw [hT_card] at hcard
  have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hM : (m : ℝ) ≤ (M : ℝ) := le_trans hm_le (Nat.le_ceil (2 * (N : ℝ) / ε))
  exact Set.mem_Iic.mpr (by exact_mod_cast hM)

end OMA.P_arxiv_2506_23498

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_23498.main := OMA.P_arxiv_2506_23498.solution
