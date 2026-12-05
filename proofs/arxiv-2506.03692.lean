import OMAStatements.S_arxiv_2506_03692
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main := by
  intro ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ hA₀ hA₁ hx d e y c b k
  have hd : (T : Matrix ι ι ℝ) *ᵥ d = b₁ := by
    show (T : Matrix ι ι ℝ) *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₁) = b₁
    rw [mulVec_mulVec, T.mul_inv, one_mulVec]
  have he : (T : Matrix ι ι ℝ) *ᵥ e = b₀ := by
    show (T : Matrix ι ι ℝ) *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₀) = b₀
    rw [mulVec_mulVec, T.mul_inv, one_mulVec]
  have hL : ∀ x : ι → ℝ, (↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) = x := by
    intro x
    rw [mulVec_mulVec, ← transpose_mul, T.mul_inv, transpose_one, one_mulVec]
  have hR : ∀ x : ι → ℝ, (T : Matrix ι ι ℝ)ᵀ *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ x) = x := by
    intro x
    rw [mulVec_mulVec, ← transpose_mul, T.inv_mul, transpose_one, one_mulVec]
  have F1 : ∀ x : ι → ℝ, x ⬝ᵥ (A₁ *ᵥ x) =
      ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) := by
    intro x
    rw [hA₁, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have F2 : ∀ x : ι → ℝ, x ⬝ᵥ (A₀ *ᵥ x) =
      ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ (diagonal a *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x)) := by
    intro x
    rw [hA₀, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have F3 : ∀ w x : ι → ℝ, ((T : Matrix ι ι ℝ) *ᵥ w) ⬝ᵥ x =
      w ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) := by
    intro w x
    rw [dotProduct_mulVec, vecMul_transpose]
  have F5 : ∀ w u : ι → ℝ, (diagonal a *ᵥ w) ⬝ᵥ u = w ⬝ᵥ (diagonal a *ᵥ u) := by
    intro w u
    rw [dotProduct_mulVec, ← mulVec_transpose, diagonal_transpose]
  have G : ∀ x : ι → ℝ, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ =
      ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) - (d ⬝ᵥ d - c₁) := by
    intro x
    rw [F1, ← hd, F3]
    simp only [add_dotProduct, dotProduct_add]
    linarith [dotProduct_comm ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) d]
  have G2 : ∀ x : ι → ℝ, x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ =
      ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ (diagonal a *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d)) -
        2 * ((diagonal a *ᵥ d - e) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d)) +
        (d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀) := by
    intro x
    rw [F2, ← he, F3]
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, mulVec_add]
    linarith [F5 d ((T : Matrix ι ι ℝ)ᵀ *ᵥ x),
      dotProduct_comm ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) (diagonal a *ᵥ d), F5 d d]
  refine ⟨⟨?_, ?_⟩, ?_, fun x => ⟨G x, G2 x⟩⟩
  · intro x1 x2 h
    have h' : (T : Matrix ι ι ℝ)ᵀ *ᵥ x1 = (T : Matrix ι ι ℝ)ᵀ *ᵥ x2 := add_right_cancel h
    rw [← hL x1, h', hL x2]
  · intro w
    refine ⟨(↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (w - d), ?_⟩
    show (T : Matrix ι ι ℝ)ᵀ *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (w - d)) + d = w
    rw [hR, sub_add_cancel]
  · obtain ⟨x0, hx0⟩ := hx
    have h1 := G x0
    rw [hx0] at h1
    have hnn : 0 ≤ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x0 + d) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x0 + d) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    show 0 ≤ d ⬝ᵥ d - c₁
    linarith
