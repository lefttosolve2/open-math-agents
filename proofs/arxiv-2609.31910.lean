import OMAStatements.S_arxiv_2609_31910

open Polynomial

theorem OMA.key {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (f : F) (hf : 1 < v f) (G : F[X])
    (hG : ∀ i, v (G.coeff i) ≤ 1) (hl : v G.leadingCoeff = 1) :
    v (G.eval f) = v f ^ G.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_range_succ]
  have hlead : v (G.coeff G.natDegree * f ^ G.natDegree) = v f ^ G.natDegree := by
    rw [map_mul, map_pow]; rw [Polynomial.leadingCoeff] at hl; rw [hl, one_mul]
  rw [Valuation.map_add_eq_of_lt_right, hlead]
  rw [hlead]
  have hpos : (0 : Γ) < v f ^ G.natDegree := pow_pos (lt_trans zero_lt_one hf) _
  apply Valuation.map_sum_lt' v hpos
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow]
  calc v (G.coeff i) * v f ^ i ≤ 1 * v f ^ i := mul_le_mul_left (hG i) _
    _ = v f ^ i := one_mul _
    _ < v f ^ G.natDegree := pow_lt_pow_right₀ hf hi

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31910.main := by
  intro F Γ _ _ v f hf
  refine ⟨?_, ?_⟩
  · intro G H hG hH hGl hHl
    have h0 : v f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf)
    rw [map_div₀, OMA.key v f hf G hG hGl, OMA.key v f hf H hH hHl, zpow_sub₀ h0]
    simp
  · intro k _ G hG hmem
    have hne : G ≠ 0 := by rintro rfl; simp at hG
    have h := Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
      (v := v) (A := k) f hf hne
    obtain ⟨c, hc⟩ : ∃ c : k, (c : F) = G.aeval f := ⟨⟨_, hmem⟩, rfl⟩
    have hle : v (G.aeval f) ≤ 1 := by
      rw [← hc]; exact Valuation.IsTrivialOn.valuation_algebraMap_le_one (v := v) c
    rw [h] at hle
    exact absurd hle (not_le.mpr (one_lt_pow₀ hf hG.ne'))
