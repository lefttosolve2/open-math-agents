import OMAStatements.S_arxiv_2510_27142
import Mathlib

/-!
`sinhFactor z⁻¹ = - sinhFactor z`. Exchanging the two diagrams, replacing `k` by `-k - 1`
(an involution) and `u` by `u⁻¹` turns every argument of `sinhFactor` into its inverse and swaps
the two products. Each factor changes sign, which gives `(-1)` to the number of boxes in each
product; the sign in the statement squares this to one.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27142.main := by
  intro N _ lam μ k u q κ
  have hs : ∀ z : ℂˣ, OMA.S_arxiv_2510_27142.sinhFactor z⁻¹
      = -OMA.S_arxiv_2510_27142.sinhFactor z := by
    intro z
    unfold OMA.S_arxiv_2510_27142.sinhFactor
    rw [inv_inv]
    ring
  have hk : -(-k - 1) - 1 = k := by ring
  have h1 : ∀ box, OMA.S_arxiv_2510_27142.sinhFactor
      (u⁻¹ * (OMA.S_arxiv_2510_27142.boxWeight q κ lam μ box)⁻¹)
      = -OMA.S_arxiv_2510_27142.sinhFactor
        (u * OMA.S_arxiv_2510_27142.boxWeight q κ lam μ box) := by
    intro box
    rw [← mul_inv, hs]
  have h2 : ∀ box, OMA.S_arxiv_2510_27142.sinhFactor
      (u⁻¹ * OMA.S_arxiv_2510_27142.boxWeight q κ μ lam box)
      = -OMA.S_arxiv_2510_27142.sinhFactor
        (u * (OMA.S_arxiv_2510_27142.boxWeight q κ μ lam box)⁻¹) := by
    intro box
    rw [← hs, mul_inv, inv_inv]
  have hX : ∀ a : ℕ, (-1 : ℂ) ^ a * (-1 : ℂ) ^ a = 1 := by
    intro a
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  unfold OMA.S_arxiv_2510_27142.nekrasov
  rw [hk]
  simp only [h1, h2, Finset.prod_neg, pow_add]
  linear_combination
    (-((∏ box ∈ OMA.S_arxiv_2510_27142.colorBoxes μ (-k - 1),
          OMA.S_arxiv_2510_27142.sinhFactor
            (u * (OMA.S_arxiv_2510_27142.boxWeight q κ μ lam box)⁻¹))
        * (∏ box ∈ OMA.S_arxiv_2510_27142.colorBoxes lam k,
          OMA.S_arxiv_2510_27142.sinhFactor
            (u * OMA.S_arxiv_2510_27142.boxWeight q κ lam μ box))
        * ((-1 : ℂ) ^ (OMA.S_arxiv_2510_27142.colorBoxes μ (-k - 1)).card
          * (-1 : ℂ) ^ (OMA.S_arxiv_2510_27142.colorBoxes μ (-k - 1)).card)))
      * hX (OMA.S_arxiv_2510_27142.colorBoxes lam k).card
    - ((∏ box ∈ OMA.S_arxiv_2510_27142.colorBoxes μ (-k - 1),
          OMA.S_arxiv_2510_27142.sinhFactor
            (u * (OMA.S_arxiv_2510_27142.boxWeight q κ μ lam box)⁻¹))
        * (∏ box ∈ OMA.S_arxiv_2510_27142.colorBoxes lam k,
          OMA.S_arxiv_2510_27142.sinhFactor
            (u * OMA.S_arxiv_2510_27142.boxWeight q κ lam μ box)))
      * hX (OMA.S_arxiv_2510_27142.colorBoxes μ (-k - 1)).card
