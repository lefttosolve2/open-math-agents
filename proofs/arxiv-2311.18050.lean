import OMAStatements.S_arxiv_2311_18050
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _hsym hpos S hne γ hγ
  have hγ0 : γ ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hne
    have h1 := hγ x hx
    rw [h0, map_zero, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  have hβ : 0 < B γ γ := hpos γ hγ0
  rw [convexHull_vadd, Set.mem_vadd_set_iff_neg_vadd_mem]
  simp only [vadd_eq_add, add_zero, neg_smul, neg_neg]
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw0, _, hw⟩
    refine ⟨fun x => B γ γ * w x, fun x hx => mul_nonneg hβ.le (hw0 x hx), ?_⟩
    have h2 : ∑ x ∈ S, (B γ γ * w x) • x = B γ γ • ∑ x ∈ S, w x • x := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun x _ => by rw [mul_smul])
    rw [h2, hw, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
  · rintro ⟨c, hc0, hc⟩
    have hsum : B γ γ = ∑ x ∈ S, c x := by
      calc B γ γ = B γ (∑ x ∈ S, c x • x) := by rw [hc]
        _ = ∑ x ∈ S, c x * B γ x := by simp only [map_sum, map_smul, smul_eq_mul]
        _ = ∑ x ∈ S, c x := Finset.sum_congr rfl (fun x hx => by rw [hγ x hx, mul_one])
    refine ⟨fun x => (B γ γ)⁻¹ * c x,
      fun x hx => mul_nonneg (inv_nonneg.mpr hβ.le) (hc0 x hx), ?_, ?_⟩
    · rw [← Finset.mul_sum, ← hsum, inv_mul_cancel₀ hβ.ne']
    · have h2 : ∑ x ∈ S, ((B γ γ)⁻¹ * c x) • x = (B γ γ)⁻¹ • ∑ x ∈ S, c x • x := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl (fun x _ => by rw [mul_smul])
      rw [h2, hc]
