import OMAStatements.S_arxiv_2311_18050

namespace OMA.P_arxiv_2311_18050

open OMA.S_arxiv_2311_18050
open scoped Pointwise

theorem solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _ hpos S hne γ hγ
  have hγ_ne : γ ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hne
    have h1 := hγ x hx
    rw [h0, map_zero, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  have hBγγ_pos : 0 < B γ γ := hpos γ hγ_ne
  have hBγγ_ne : B γ γ ≠ 0 := hBγγ_pos.ne'
  let v : N := -(B γ γ)⁻¹ • γ
  -- Shift of convex hull: 0 ∈ convexHull ℚ (v +ᵥ S) ↔ -v ∈ convexHull ℚ S!
  have hshift : (0 : N) ∈ convexHull ℚ (v +ᵥ (S : Set N)) ↔ (B γ γ)⁻¹ • γ ∈ convexHull ℚ (S : Set N) := by
    rw [convexHull_vadd, Set.mem_vadd_set_iff_neg_vadd_mem]
    simp [v]
  rw [hshift, Finset.convexHull_eq]
  constructor
  · rintro ⟨w, hw0, hw1, hcomb⟩
    refine ⟨fun x => (B γ γ) * w x, fun x hx => mul_nonneg hBγγ_pos.le (hw0 x hx), ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 S id hw1] at hcomb
    simp only [id_eq] at hcomb
    calc ∑ x ∈ S, (B γ γ * w x) • x
        = ∑ x ∈ S, B γ γ • (w x • x) := Finset.sum_congr rfl fun x _ => mul_smul _ _ _
      _ = B γ γ • ∑ x ∈ S, w x • x := (Finset.smul_sum).symm
      _ = B γ γ • ((B γ γ)⁻¹ • γ) := by rw [hcomb]
      _ = (B γ γ * (B γ γ)⁻¹) • γ := (mul_smul _ _ _).symm
      _ = γ := by rw [mul_inv_cancel₀ hBγγ_ne, one_smul]
  · rintro ⟨c, hc0, hcsum⟩
    have hsum_c : ∑ x ∈ S, c x = B γ γ := by
      have h1 : B γ (∑ x ∈ S, c x • x) = B γ γ := congrArg (B γ) hcsum
      rw [map_sum] at h1
      have h2 : ∑ x ∈ S, B γ (c x • x) = ∑ x ∈ S, c x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [map_smul, smul_eq_mul, hγ x hx, mul_one]
      rw [h2] at h1
      exact h1
    let w : N → ℚ := fun x => (B γ γ)⁻¹ * c x
    have hw0 : ∀ x ∈ S, 0 ≤ w x := fun x hx =>
      mul_nonneg (inv_nonneg.mpr hBγγ_pos.le) (hc0 x hx)
    have hw1 : ∑ x ∈ S, w x = 1 := by
      dsimp only [w]
      rw [← Finset.mul_sum, hsum_c, inv_mul_cancel₀ hBγγ_ne]
    refine ⟨w, hw0, hw1, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 S id hw1]
    simp only [id_eq, w]
    calc ∑ x ∈ S, ((B γ γ)⁻¹ * c x) • x
        = ∑ x ∈ S, (B γ γ)⁻¹ • (c x • x) := Finset.sum_congr rfl fun x _ => mul_smul _ _ _
      _ = (B γ γ)⁻¹ • ∑ x ∈ S, c x • x := (Finset.smul_sum).symm
      _ = (B γ γ)⁻¹ • γ := by rw [hcsum]

end OMA.P_arxiv_2311_18050

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main :=
  OMA.P_arxiv_2311_18050.solution
