import OMAStatements.S_arxiv_2609_31910

-- Problem: arxiv-2609.31910
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31910.main := by
  intro F Γ _ _ v f hf
  have hf0 : v f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf)
  have key : ∀ G : Polynomial F, (∀ i, v (G.coeff i) ≤ 1) → v G.leadingCoeff = 1 →
      v (G.eval f) = v f ^ G.natDegree := by
    intro G hG hlc
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
    have htop : v (G.coeff G.natDegree * f ^ G.natDegree) = v f ^ G.natDegree := by
      rw [map_mul, map_pow, Polynomial.coeff_natDegree, hlc, one_mul]
    have hlow : v (∑ i ∈ Finset.range G.natDegree, G.coeff i * f ^ i) <
        v (G.coeff G.natDegree * f ^ G.natDegree) := by
      rw [htop]
      apply v.map_sum_lt (pow_ne_zero _ hf0)
      intro i hi
      rw [map_mul, map_pow]
      calc v (G.coeff i) * v f ^ i ≤ 1 * v f ^ i := mul_le_mul' (hG i) le_rfl
        _ = v f ^ i := one_mul _
        _ < v f ^ G.natDegree := pow_lt_pow_right₀ hf (Finset.mem_range.1 hi)
    rw [v.map_add_eq_of_lt_right hlow, htop]
  refine ⟨?_, ?_⟩
  · intro G H hG hH hGl hHl
    rw [map_div₀, key G hG hGl, key H hH hHl, zpow_sub₀ hf0, zpow_natCast, zpow_natCast]
  · intro k _ G hG hmem
    have hc : algebraMap k F ⟨_, hmem⟩ = Polynomial.aeval f G := rfl
    have hG0 : G ≠ 0 := by
      rintro rfl
      simp at hG
    have hinj : Function.Injective (algebraMap k F) := (algebraMap k F).injective
    have hco : ∀ i, v ((G.map (algebraMap k F)).coeff i) ≤ 1 := by
      intro i
      rw [Polynomial.coeff_map]
      by_cases h0 : G.coeff i = 0
      · rw [h0, map_zero, map_zero]
        exact zero_le
      · exact le_of_eq (Valuation.IsTrivialOn.eq_one _ h0)
    have hlc : v (G.map (algebraMap k F)).leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff_map_of_injective hinj]
      exact Valuation.IsTrivialOn.eq_one _ (Polynomial.leadingCoeff_ne_zero.2 hG0)
    have hval := key _ hco hlc
    rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.eval_map,
      ← Polynomial.aeval_def, ← hc] at hval
    have hgt : 1 < v f ^ G.natDegree := one_lt_pow₀ hf (Nat.pos_iff_ne_zero.1 hG)
    have hle : v (algebraMap k F ⟨_, hmem⟩) ≤ 1 := by
      by_cases h0 : (⟨_, hmem⟩ : k) = 0
      · rw [h0, map_zero, map_zero]
        exact zero_le
      · exact le_of_eq (Valuation.IsTrivialOn.eq_one _ h0)
    rw [hval] at hle
    exact absurd hgt (not_lt.2 hle)
