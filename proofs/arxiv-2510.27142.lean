import OMAStatements.S_arxiv_2510_27142
import Mathlib

open OMA.S_arxiv_2510_27142 in
theorem OMA.sinh_inv (z : ℂˣ) : sinhFactor z⁻¹ = -sinhFactor z := by
  unfold sinhFactor
  rw [inv_inv]
  ring

open OMA.S_arxiv_2510_27142 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27142.main := by
  intro N _ lam μ k u q κ
  unfold nekrasov
  have hk : -(-k - 1) - 1 = k := by ring
  rw [hk]
  have h1 : ∀ box ∈ colorBoxes lam k,
      sinhFactor (u⁻¹ * (boxWeight q κ lam μ box)⁻¹) = -sinhFactor (u * boxWeight q κ lam μ box) := by
    intro box _
    rw [← OMA.sinh_inv, mul_inv]
  have h2 : ∀ box ∈ colorBoxes μ (-k - 1),
      sinhFactor (u⁻¹ * boxWeight q κ μ lam box) = -sinhFactor (u * (boxWeight q κ μ lam box)⁻¹) := by
    intro box _
    rw [← OMA.sinh_inv, mul_inv, inv_inv]
  rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2, Finset.prod_neg, Finset.prod_neg]
  set A := (colorBoxes lam k).card
  set B := (colorBoxes μ (-k - 1)).card
  have hs : ((-1 : ℂ) ^ (A + B)) * ((-1) ^ A * (-1) ^ B) = 1 := by
    rw [← pow_add, ← pow_add, ← two_mul, pow_mul]
    norm_num
  linear_combination (-(∏ box ∈ colorBoxes μ (-k - 1), sinhFactor (u * (boxWeight q κ μ lam box)⁻¹)) *
      ∏ box ∈ colorBoxes lam k, sinhFactor (u * boxWeight q κ lam μ box)) * hs
