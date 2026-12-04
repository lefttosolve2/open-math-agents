import OMAStatements.S_arxiv_2609_31910

namespace OMA.X_arxiv_2609_31910

open Polynomial

theorem key {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (f : F) (hf : 1 < v f) (G : F[X])
    (hc : ∀ i, v (G.coeff i) ≤ 1) (hl : v G.leadingCoeff = 1) :
    v (G.eval f) = v f ^ G.natDegree := by
  classical
  have hpos : 0 < v f := lt_of_le_of_lt zero_le hf
  rw [eval_eq_sum_range]
  refine (v.map_sum_eq_of_lt (f := fun i => G.coeff i * f ^ i) (j := G.natDegree)
    (Finset.self_mem_range_succ _) ?_).trans ?_
  · intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_range, Nat.lt_add_one_iff, Finset.mem_singleton,
      ← lt_iff_le_and_ne] at hi
    simp only [map_mul, map_pow, coeff_natDegree, hl, one_mul]
    calc v (G.coeff i) * v f ^ i ≤ 1 * v f ^ i := mul_le_mul_of_nonneg_right (hc i) zero_le
      _ = v f ^ i := one_mul _
      _ < v f ^ G.natDegree := pow_lt_pow_right₀ hf hi
  · simp only [map_mul, map_pow, coeff_natDegree, hl, one_mul]

end OMA.X_arxiv_2609_31910

open Polynomial OMA.X_arxiv_2609_31910 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31910.main := by
  intro F Γ _ _ v f hf
  have hne : v f ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hf)
  refine ⟨?_, ?_⟩
  · intro G H hG hH hlG hlH
    rw [map_div₀, key v f hf G hG hlG, key v f hf H hH hlH, zpow_sub₀ hne, zpow_natCast,
      zpow_natCast]
  · intro k _ G hG hmem
    have hG0 : G ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hG; exact lt_irrefl 0 hG
    have h1 := valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X (v := v) f hf hG0
    have hgt : 1 < v f ^ G.natDegree := one_lt_pow₀ hf (Nat.pos_iff_ne_zero.mp hG)
    rw [← h1] at hgt
    obtain ⟨c, hc⟩ : ∃ c : k, (c : F) = G.aeval f := ⟨⟨_, hmem⟩, rfl⟩
    rw [← hc] at hgt
    by_cases hc0 : c = 0
    · subst hc0; simp at hgt
    · have := Valuation.IsTrivialOn.eq_one (v := v) c hc0
      have e : (algebraMap k F c) = (c : F) := rfl
      rw [e] at this
      rw [this] at hgt
      exact lt_irrefl _ hgt
