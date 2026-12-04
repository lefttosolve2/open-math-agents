import OMAStatements.S_arxiv_2510_27142

open OMA.S_arxiv_2510_27142

private lemma sinhFactor_inv (z : ℂˣ) : sinhFactor z⁻¹ = -sinhFactor z := by
  unfold sinhFactor
  rw [inv_inv]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27142.main := by
  intro N _ lam μ k u q κ
  unfold nekrasov
  have hk : -(-k - 1) - 1 = k := by ring
  rw [hk]
  have h1 : ∏ box ∈ colorBoxes lam k, sinhFactor (u⁻¹ * (boxWeight q κ lam μ box)⁻¹) =
      (-1 : ℂ) ^ (colorBoxes lam k).card *
        ∏ box ∈ colorBoxes lam k, sinhFactor (u * boxWeight q κ lam μ box) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun box _ => ?_
    have hmul : u⁻¹ * (boxWeight q κ lam μ box)⁻¹ = (u * boxWeight q κ lam μ box)⁻¹ := by
      rw [mul_inv_rev, mul_comm]
    rw [hmul, sinhFactor_inv]
    ring
  have h2 : ∏ box ∈ colorBoxes μ (-k - 1), sinhFactor (u⁻¹ * boxWeight q κ μ lam box) =
      (-1 : ℂ) ^ (colorBoxes μ (-k - 1)).card *
        ∏ box ∈ colorBoxes μ (-k - 1), sinhFactor (u * (boxWeight q κ μ lam box)⁻¹) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun box _ => ?_
    have hmul : u⁻¹ * boxWeight q κ μ lam box = (u * (boxWeight q κ μ lam box)⁻¹)⁻¹ := by
      rw [mul_inv_rev, inv_inv, mul_comm]
    rw [hmul, sinhFactor_inv]
    ring
  rw [h1, h2, pow_add]
  have hsq : ∀ m : ℕ, (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := fun m => by
    rw [← mul_pow]
    norm_num
  calc (∏ box ∈ colorBoxes μ (-k - 1), sinhFactor (u * (boxWeight q κ μ lam box)⁻¹)) *
        (∏ box ∈ colorBoxes lam k, sinhFactor (u * boxWeight q κ lam μ box))
      = ((-1 : ℂ) ^ (colorBoxes lam k).card * (-1 : ℂ) ^ (colorBoxes lam k).card) *
        ((-1 : ℂ) ^ (colorBoxes μ (-k - 1)).card * (-1 : ℂ) ^ (colorBoxes μ (-k - 1)).card) *
        ((∏ box ∈ colorBoxes μ (-k - 1), sinhFactor (u * (boxWeight q κ μ lam box)⁻¹)) *
        (∏ box ∈ colorBoxes lam k, sinhFactor (u * boxWeight q κ lam μ box))) := by
        rw [hsq, hsq, one_mul, one_mul]
    _ = (-1 : ℂ) ^ (colorBoxes lam k).card * (-1 : ℂ) ^ (colorBoxes μ (-k - 1)).card *
        ((-1 : ℂ) ^ (colorBoxes lam k).card *
          (∏ box ∈ colorBoxes lam k, sinhFactor (u * boxWeight q κ lam μ box)) *
        ((-1 : ℂ) ^ (colorBoxes μ (-k - 1)).card *
          (∏ box ∈ colorBoxes μ (-k - 1), sinhFactor (u * (boxWeight q κ μ lam box)⁻¹)))) := by ring
