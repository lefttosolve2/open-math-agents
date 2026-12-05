import OMAStatements.S_arxiv_2311_18050

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _ hpos S hne γ hγ
  have hγ_ne : γ ≠ 0 := by
    intro h0
    rcases hne with ⟨x₀, hx₀⟩
    have h1 := hγ x₀ hx₀
    rw [h0, map_zero, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  have hBpos : 0 < B γ γ := hpos γ hγ_ne
  have hBne : B γ γ ≠ 0 := ne_of_gt hBpos
  rw [convexHull_vadd, Set.mem_vadd_set]
  have hvadd : (∃ y ∈ convexHull ℚ (S : Set N), (-(B γ γ)⁻¹ • γ) +ᵥ y = 0) ↔
      (B γ γ)⁻¹ • γ ∈ convexHull ℚ (S : Set N) := by
    constructor
    · rintro ⟨y, hy, h0⟩
      have heq : y = (B γ γ)⁻¹ • γ := by
        change -(B γ γ)⁻¹ • γ + y = 0 at h0
        rw [neg_smul, neg_add_eq_zero] at h0
        exact h0.symm
      rwa [← heq]
    · intro hmem
      refine ⟨(B γ γ)⁻¹ • γ, hmem, ?_⟩
      change -(B γ γ)⁻¹ • γ + (B γ γ)⁻¹ • γ = 0
      rw [neg_smul, neg_add_cancel]
  rw [hvadd, Finset.convexHull_eq]
  constructor
  · rintro ⟨w, hw0, hw1, hcm⟩
    rw [Finset.centerMass_eq_of_sum_1 S id hw1] at hcm
    refine ⟨fun x => B γ γ * w x, fun x hx => mul_nonneg (le_of_lt hBpos) (hw0 x hx), ?_⟩
    calc ∑ x ∈ S, (B γ γ * w x) • x
        = ∑ x ∈ S, B γ γ • (w x • x) := Finset.sum_congr rfl fun x _ => mul_smul _ _ _
      _ = B γ γ • ∑ x ∈ S, w x • x := (Finset.smul_sum).symm
      _ = B γ γ • ((B γ γ)⁻¹ • γ) := by simpa only [id_eq] using congrArg (B γ γ • ·) hcm
      _ = (B γ γ * (B γ γ)⁻¹) • γ := smul_smul _ _ _
      _ = γ := by rw [mul_inv_cancel₀ hBne, one_smul]
  · rintro ⟨c, hc0, hsum⟩
    have hsum_c : ∑ x ∈ S, c x = B γ γ := by
      calc ∑ x ∈ S, c x
          = ∑ x ∈ S, c x * B γ x := Finset.sum_congr rfl fun x hx => by rw [hγ x hx, mul_one]
        _ = ∑ x ∈ S, B γ (c x • x) := Finset.sum_congr rfl fun x _ => by
            rw [map_smul, smul_eq_mul]
        _ = B γ (∑ x ∈ S, c x • x) := (map_sum (B γ) _ _).symm
        _ = B γ γ := by rw [hsum]
    let w : N → ℚ := fun x => (B γ γ)⁻¹ * c x
    have hw0 : ∀ x ∈ S, 0 ≤ w x := fun x hx =>
      mul_nonneg (inv_nonneg.mpr (le_of_lt hBpos)) (hc0 x hx)
    have hw1 : ∑ x ∈ S, w x = 1 := by
      dsimp only [w]
      rw [← Finset.mul_sum, hsum_c, inv_mul_cancel₀ hBne]
    refine ⟨w, hw0, hw1, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 S id hw1]
    dsimp only [w, id_eq]
    calc ∑ x ∈ S, ((B γ γ)⁻¹ * c x) • x
        = ∑ x ∈ S, (B γ γ)⁻¹ • (c x • x) := Finset.sum_congr rfl fun x _ => mul_smul _ _ _
      _ = (B γ γ)⁻¹ • ∑ x ∈ S, c x • x := (Finset.smul_sum).symm
      _ = (B γ γ)⁻¹ • γ := by rw [hsum]
