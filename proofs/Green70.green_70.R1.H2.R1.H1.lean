import OMAReductions.R_Green70_green_70_R1_H2_R1

/-! The subsumption step of reduction `Green70.green_70.R1.H2.R1`: the regime `4 ≤ k` and `6 ≤ ℓ`
implies every regime with `ℓ ≠ 5`. For `k' = max k 4` and `ℓ' = max ℓ 6` the hypothesis applies,
and both conclusions descend: a subset of a collinear set is collinear (`Collinear.subset`), and
`Green70.HasMutuallyVisible.mono` lowers the visibility parameter. Apache-2.0. -/

theorem OMA.solution : OMA.R_Green70_green_70_R1_H2_R1.H1 := by
  intro h k ℓ hℓ
  obtain ⟨n₀, hn₀⟩ := h (max k 4) (max ℓ 6) (le_max_right k 4) (le_max_right ℓ 6)
  refine ⟨n₀, fun P hP => ?_⟩
  rcases hn₀ P hP with hc | hv
  · left
    obtain ⟨S, hSP, hcard, hcol⟩ := hc
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show k ≤ S.card by omega)
    exact ⟨T, hTS.trans hSP, hTcard, Collinear.subset (by intro x hx; exact hTS hx) hcol⟩
  · right
    exact Green70.HasMutuallyVisible.mono (le_max_left ℓ 6) hv
