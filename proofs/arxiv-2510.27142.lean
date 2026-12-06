import OMAStatements.S_arxiv_2510_27142

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27142.main := by
  intro N _ lam μ k u q κ
  have hsinh : ∀ z : ℂˣ,
      OMA.S_arxiv_2510_27142.sinhFactor z⁻¹ = -OMA.S_arxiv_2510_27142.sinhFactor z := by
    intro z
    simp [OMA.S_arxiv_2510_27142.sinhFactor]
  have hk : (-(-k - 1) - 1 : ZMod N) = k := by ring
  unfold OMA.S_arxiv_2510_27142.nekrasov
  rw [hk]
  have h1 : ∀ box,
      OMA.S_arxiv_2510_27142.sinhFactor (u⁻¹ * (OMA.S_arxiv_2510_27142.boxWeight q κ lam μ box)⁻¹) =
        -OMA.S_arxiv_2510_27142.sinhFactor (u * OMA.S_arxiv_2510_27142.boxWeight q κ lam μ box) := by
    intro box
    rw [← hsinh (u * OMA.S_arxiv_2510_27142.boxWeight q κ lam μ box), mul_inv_rev, mul_comm]
  have h2 : ∀ box,
      OMA.S_arxiv_2510_27142.sinhFactor (u⁻¹ * OMA.S_arxiv_2510_27142.boxWeight q κ μ lam box) =
        -OMA.S_arxiv_2510_27142.sinhFactor (u * (OMA.S_arxiv_2510_27142.boxWeight q κ μ lam box)⁻¹) := by
    intro box
    rw [← hsinh (u * (OMA.S_arxiv_2510_27142.boxWeight q κ μ lam box)⁻¹), mul_inv_rev, inv_inv,
      mul_comm]
  simp_rw [h1, h2, Finset.prod_neg]
  have hsq : ∀ n : ℕ, (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    intro n
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [pow_add]
  calc
    (∏ box ∈ OMA.S_arxiv_2510_27142.colorBoxes μ (-k - 1),
        OMA.S_arxiv_2510_27142.sinhFactor (u * (OMA.S_arxiv_2510_27142.boxWeight q κ μ lam box)⁻¹)) *
      ∏ box ∈ OMA.S_arxiv_2510_27142.colorBoxes lam k,
        OMA.S_arxiv_2510_27142.sinhFactor (u * OMA.S_arxiv_2510_27142.boxWeight q κ lam μ box)
      = ((-1 : ℂ) ^ (OMA.S_arxiv_2510_27142.colorBoxes lam k).card *
          (-1 : ℂ) ^ (OMA.S_arxiv_2510_27142.colorBoxes lam k).card) *
        ((-1 : ℂ) ^ (OMA.S_arxiv_2510_27142.colorBoxes μ (-k - 1)).card *
          (-1 : ℂ) ^ (OMA.S_arxiv_2510_27142.colorBoxes μ (-k - 1)).card) *
        ((∏ box ∈ OMA.S_arxiv_2510_27142.colorBoxes μ (-k - 1),
            OMA.S_arxiv_2510_27142.sinhFactor (u * (OMA.S_arxiv_2510_27142.boxWeight q κ μ lam box)⁻¹)) *
          ∏ box ∈ OMA.S_arxiv_2510_27142.colorBoxes lam k,
            OMA.S_arxiv_2510_27142.sinhFactor (u * OMA.S_arxiv_2510_27142.boxWeight q κ lam μ box)) := by
        rw [hsq, hsq, one_mul, one_mul]
    _ = _ := by ring
