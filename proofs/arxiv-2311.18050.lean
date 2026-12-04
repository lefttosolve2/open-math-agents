import OMAStatements.S_arxiv_2311_18050
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _ hpos S hne γ hγ
  obtain ⟨x0, hx0⟩ := hne
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    have := hγ x0 hx0
    simp at this
  have hB : 0 < B γ γ := hpos γ hγ0
  have hBsum : ∀ c : N → ℚ, B γ (∑ x ∈ S, c x • x) = ∑ x ∈ S, c x := by
    intro c
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [map_smul, hγ x hx, smul_eq_mul, mul_one]
  rw [convexHull_vadd, Set.mem_vadd_set]
  constructor
  · rintro ⟨y, hy, hy0⟩
    rw [Finset.mem_convexHull'] at hy
    obtain ⟨w, hw0, hw1, hwy⟩ := hy
    have hy' : y = (B γ γ)⁻¹ • γ := by
      rw [vadd_eq_add, neg_smul, neg_add_eq_zero] at hy0
      exact hy0.symm
    refine ⟨fun x => B γ γ * w x, fun x hx => mul_nonneg hB.le (hw0 x hx), ?_⟩
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hwy, hy', smul_smul, mul_inv_cancel₀ hB.ne', one_smul]
  · rintro ⟨c, hc0, hcγ⟩
    refine ⟨(B γ γ)⁻¹ • γ, ?_, ?_⟩
    · rw [Finset.mem_convexHull']
      refine ⟨fun x => (B γ γ)⁻¹ * c x, fun x hx => mul_nonneg (inv_nonneg.mpr hB.le) (hc0 x hx), ?_, ?_⟩
      · rw [← Finset.mul_sum, ← hBsum, hcγ, inv_mul_cancel₀ hB.ne']
      · simp_rw [mul_smul]
        rw [← Finset.smul_sum, hcγ]
    · rw [vadd_eq_add, neg_smul, neg_add_cancel]
