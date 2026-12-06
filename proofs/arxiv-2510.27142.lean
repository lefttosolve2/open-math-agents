import OMAStatements.S_arxiv_2510_27142

open OMA.S_arxiv_2510_27142

private lemma sinhFactor_inv (z : ℂˣ) : sinhFactor z⁻¹ = -sinhFactor z := by
  simp [sinhFactor]

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27142.main := by
  intro N _ lam μ k u q κ
  simp only [nekrasov]
  have hk : -(-k - 1) - 1 = k := by ring
  rw [hk]
  have h1 : ∏ box ∈ colorBoxes μ (-k - 1), sinhFactor (u * (boxWeight q κ μ lam box)⁻¹) =
      (-1 : ℂ) ^ (colorBoxes μ (-k - 1)).card *
        ∏ box ∈ colorBoxes μ (-k - 1), sinhFactor (u⁻¹ * boxWeight q κ μ lam box) := by
    have heq : ∀ box, sinhFactor (u * (boxWeight q κ μ lam box)⁻¹) =
        -sinhFactor (u⁻¹ * boxWeight q κ μ lam box) := fun box => by
      rw [← sinhFactor_inv (u⁻¹ * boxWeight q κ μ lam box), mul_inv, inv_inv]
    simp_rw [heq, Finset.prod_neg]
  have h2 : ∏ box ∈ colorBoxes lam k, sinhFactor (u * boxWeight q κ lam μ box) =
      (-1 : ℂ) ^ (colorBoxes lam k).card *
        ∏ box ∈ colorBoxes lam k, sinhFactor (u⁻¹ * (boxWeight q κ lam μ box)⁻¹) := by
    have heq : ∀ box, sinhFactor (u * boxWeight q κ lam μ box) =
        -sinhFactor (u⁻¹ * (boxWeight q κ lam μ box)⁻¹) := fun box => by
      rw [← sinhFactor_inv (u⁻¹ * (boxWeight q κ lam μ box)⁻¹), mul_inv, inv_inv, inv_inv]
    simp_rw [heq, Finset.prod_neg]
  rw [h1, h2, pow_add]
  ring
