import OMAStatements.S_arxiv_2311_18050

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _ hpos S hne γ hγ
  have hγ_ne : γ ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hne
    exact zero_ne_one (by simpa only [LinearMap.BilinForm.zero_left] using hγ x hx)
  have hnorm_pos : 0 < B γ γ := hpos γ hγ_ne
  have hnorm_ne : B γ γ ≠ 0 := ne_of_gt hnorm_pos
  have htranslate :
      (0 : N) ∈ convexHull ℚ ((-(B γ γ)⁻¹ • γ) +ᵥ (S : Set N)) ↔
        (B γ γ)⁻¹ • γ ∈ convexHull ℚ (S : Set N) := by
    rw [convexHull_vadd, Set.mem_vadd_set]
    constructor
    · rintro ⟨y, hy, hz⟩
      have hy_eq : y = (B γ γ)⁻¹ • γ := by
        apply eq_of_sub_eq_zero
        simpa only [vadd_eq_add, neg_smul, sub_eq_add_neg, add_comm] using hz
      exact hy_eq ▸ hy
    · intro h
      exact ⟨_, h, by simp [vadd_eq_add, neg_smul]⟩
  rw [htranslate, Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw, _, hsum⟩
    refine ⟨fun x => B γ γ * w x, fun x hx => mul_nonneg hnorm_pos.le (hw x hx), ?_⟩
    simp only [mul_smul]
    rw [← Finset.smul_sum, hsum, ← mul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
  · rintro ⟨c, hc, hsum⟩
    have hmass : ∑ x ∈ S, c x = B γ γ := calc
      ∑ x ∈ S, c x = ∑ x ∈ S, (B γ) (c x • x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [LinearMap.BilinForm.smul_right, hγ x hx, mul_one]
      _ = B γ (∑ x ∈ S, c x • x) := (map_sum (B γ) _ _).symm
      _ = B γ γ := by rw [hsum]
    refine ⟨fun x => (B γ γ)⁻¹ * c x,
      fun x hx => mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hc x hx), ?_, ?_⟩
    · rw [← Finset.mul_sum, hmass, inv_mul_cancel₀ hnorm_ne]
    · simp only [mul_smul, ← Finset.smul_sum, hsum]
