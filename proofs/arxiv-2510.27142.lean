import OMAStatements.S_arxiv_2510_27142
import Mathlib

open OMA.S_arxiv_2510_27142 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27142.main := by
  intro N _ lam μ k u q κ
  have hs : ∀ z : ℂˣ, sinhFactor z⁻¹ = - sinhFactor z := by
    intro z; simp [sinhFactor]
  simp only [nekrasov]
  have hk : -(-k - 1) - 1 = k := by ring
  rw [hk]
  have e1 : ∀ box, sinhFactor (u⁻¹ * (boxWeight q κ lam μ box)⁻¹) =
      - sinhFactor (u * boxWeight q κ lam μ box) := by
    intro box; rw [← mul_inv, hs]
  have e2 : ∀ box, sinhFactor (u⁻¹ * boxWeight q κ μ lam box) =
      - sinhFactor (u * (boxWeight q κ μ lam box)⁻¹) := by
    intro box; rw [← hs, mul_inv, inv_inv]
  rw [Finset.prod_congr rfl (fun box _ => e1 box), Finset.prod_congr rfl (fun box _ => e2 box),
    Finset.prod_neg, Finset.prod_neg, pow_add]
  have h1 : ((-1 : ℂ) ^ (colorBoxes lam k).card) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  have h2 : ((-1 : ℂ) ^ (colorBoxes μ (-k - 1)).card) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  set A := ∏ box ∈ colorBoxes μ (-k - 1), sinhFactor (u * (boxWeight q κ μ lam box)⁻¹)
  set B := ∏ box ∈ colorBoxes lam k, sinhFactor (u * boxWeight q κ lam μ box)
  linear_combination (-(A * B) * ((-1 : ℂ) ^ (colorBoxes μ (-k - 1)).card) ^ 2) * h1 +
    (-(A * B)) * h2
