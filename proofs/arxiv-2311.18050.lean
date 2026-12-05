import OMAStatements.S_arxiv_2311_18050
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _ hpos S hne γ hγ
  obtain ⟨x0, hx0⟩ := hne
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    have h := hγ x0 hx0
    simp at h
  have hq : B γ γ ≠ 0 := (hpos γ hγ0).ne'
  rw [convexHull_vadd, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_zero, neg_smul, neg_neg,
    Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw0, -, hw⟩
    refine ⟨fun x => B γ γ * w x, fun x hx => mul_nonneg (hpos γ hγ0).le (hw0 x hx), ?_⟩
    simp_rw [mul_smul, ← Finset.smul_sum, hw, smul_smul, mul_inv_cancel₀ hq, one_smul]
  · rintro ⟨c, hc0, hc⟩
    have hsum : ∑ x ∈ S, c x = B γ γ := by
      have h := congrArg (B γ) hc
      rw [map_sum] at h
      rw [← h]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [map_smul, smul_eq_mul, hγ x hx, mul_one]
    refine ⟨fun x => (B γ γ)⁻¹ * c x, fun x hx => mul_nonneg (inv_nonneg.2 (hpos γ hγ0).le) (hc0 x hx),
      ?_, ?_⟩
    · rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hq]
    · simp_rw [mul_smul, ← Finset.smul_sum, hc]
