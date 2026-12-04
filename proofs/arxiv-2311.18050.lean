import OMAStatements.S_arxiv_2311_18050
import Mathlib

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _hsym hpos S hne γ hγ
  obtain ⟨x0, hx0⟩ := hne
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    have := hγ x0 hx0
    simp at this
  have hb : 0 < B γ γ := hpos γ hγ0
  have hbne : B γ γ ≠ 0 := hb.ne'
  have key : ∀ c : N → ℚ, (B γ) (∑ x ∈ S, c x • x) = ∑ x ∈ S, c x := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_smul, hγ x hx, smul_eq_mul, mul_one]
  rw [convexHull_vadd, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_zero, neg_smul, neg_neg,
    Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw0, hw1, hws⟩
    refine ⟨fun x => B γ γ * w x, fun x hx => mul_nonneg hb.le (hw0 x hx), ?_⟩
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hws, smul_smul, mul_inv_cancel₀ hbne, one_smul]
  · rintro ⟨c, hc0, hcs⟩
    have hsum : ∑ x ∈ S, c x = B γ γ := by rw [← key c, hcs]
    refine ⟨fun x => (B γ γ)⁻¹ * c x, fun x hx => mul_nonneg (inv_nonneg.mpr hb.le) (hc0 x hx), ?_, ?_⟩
    · rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hbne]
    · simp_rw [mul_smul]
      rw [← Finset.smul_sum, hcs]
