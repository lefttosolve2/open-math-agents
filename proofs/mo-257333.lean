import OMAStatements.S_mo_257333

open OMA.S_mo_257333

private theorem coordinate_witness (N : ℕ) (M : Space N ≃L[ℝ] Space N)
    (i : Fin N) (c : ℝ) (hc : 0 < c) :
    ∃ s : Space N, ‖s‖ = Real.sqrt N ∧
      (∀ j : Fin N, j ≠ i → angularScore M s j = 0) ∧
      (largeDirections M s c).card ≤ 1 := by
  classical
  let s : Space N := EuclideanSpace.single i (Real.sqrt N)
  have coord (j : Fin N) : inner ℝ (M s) (dualDirection M j) = s j := by
    rw [dualDirection, ContinuousLinearMap.adjoint_inner_right]
    change inner ℝ (M.symm (M s)) (EuclideanSpace.basisFun (Fin N) ℝ j) = s j
    rw [M.symm_apply_apply, EuclideanSpace.inner_basisFun_real]
  have off_axis (j : Fin N) (hj : j ≠ i) : angularScore M s j = 0 := by
    simp [angularScore, InnerProductGeometry.cos_angle, coord, s, EuclideanSpace.single, hj]
  refine ⟨s, ?_, off_axis, ?_⟩
  · simp [s, EuclideanSpace.single, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  · have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
    have positive : 0 < c / (N : ℝ) ^ 3 := by positivity
    have subset : largeDirections M s c ⊆ {i} := by
      intro j hj
      by_contra h
      have hji : j ≠ i := by simpa using h
      have bound : c / (N : ℝ) ^ 3 ≤ angularScore M s j :=
        (Finset.mem_filter.mp hj).2
      rw [off_axis j hji] at bound
      exact (not_lt_of_ge bound) positive
    simpa using Finset.card_le_card subset

theorem OMA.solution : type_of% @OMA.S_mo_257333.main := by
  refine ⟨coordinate_witness, ?_⟩
  intro M
  rintro ⟨c, d, hc, hd, N₀, bound⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
  let N := max N₀ (n + 1)
  have hN : n + 1 ≤ N := le_max_right _ _
  have hpos : 0 < N := (Nat.succ_pos n).trans_le hN
  have hlarge : 1 / d < (N : ℝ) :=
    hn.trans_le (by exact_mod_cast (Nat.le_succ n).trans hN)
  have hdN : 1 < d * N := by simpa [mul_comm] using (div_lt_iff₀ hd).mp hlarge
  obtain ⟨s, hs, _, hcard⟩ := coordinate_witness N (M N) ⟨0, hpos⟩ c hc
  have upper : ((largeDirections (M N) s c).card : ℝ) ≤ 1 := by exact_mod_cast hcard
  exact (not_lt_of_ge ((bound N (le_max_left _ _) hpos s hs).trans upper)) hdN
