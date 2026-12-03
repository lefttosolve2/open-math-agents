import OMAStatements.S_arxiv_2506_03692
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main := by
  intro ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ hA₀ hA₁ hex
  dsimp only
  set d := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₁ with hd
  set e := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₀ with he
  have hTd : (T : Matrix ι ι ℝ) *ᵥ d = b₁ := by
    rw [hd, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hTe : (T : Matrix ι ι ℝ) *ᵥ e = b₀ := by
    rw [he, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hdot : ∀ (v x : ι → ℝ),
      ((T : Matrix ι ι ℝ) *ᵥ v) ⬝ᵥ x = v ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) := by
    intro v x
    rw [dotProduct_comm, dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
  have hq : ∀ (M : Matrix ι ι ℝ) (x : ι → ℝ),
      x ⬝ᵥ (((T : Matrix ι ι ℝ) * M * (T : Matrix ι ι ℝ)ᵀ) *ᵥ x) =
        ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ (M *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x)) := by
    intro M x
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, hdot, dotProduct_comm]
  have hA₁' : A₁ = (T : Matrix ι ι ℝ) * 1 * (T : Matrix ι ι ℝ)ᵀ := by
    rw [hA₁, Matrix.mul_one]
  have key1 : ∀ x : ι → ℝ, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ =
      ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) - (d ⬝ᵥ d - c₁) := by
    intro x
    rw [hA₁', hq, one_mulVec, ← hTd, hdot]
    generalize (T : Matrix ι ι ℝ)ᵀ *ᵥ x = u
    simp only [add_dotProduct, dotProduct_add]
    rw [dotProduct_comm d u]
    ring
  have key2 : ∀ x : ι → ℝ, x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ =
      ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ (diagonal a *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d)) -
        2 * ((diagonal a *ᵥ d - e) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d)) +
        (d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀) := by
    intro x
    rw [hA₀, hq, ← hTe, hdot]
    generalize (T : Matrix ι ι ℝ)ᵀ *ᵥ x = u
    have hs : u ⬝ᵥ (diagonal a *ᵥ d) = d ⬝ᵥ (diagonal a *ᵥ u) := by
      simp only [mulVec_diagonal, dotProduct]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hs2 : (diagonal a *ᵥ d) ⬝ᵥ u = d ⬝ᵥ (diagonal a *ᵥ u) := by
      rw [dotProduct_comm, hs]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, sub_dotProduct]
    rw [hs, hs2, dotProduct_comm (diagonal a *ᵥ d) d]
    ring
  refine ⟨⟨fun x x' h => ?_, fun z => ?_⟩, ?_, fun x => ⟨key1 x, key2 x⟩⟩
  · simp only at h
    have h' : (T : Matrix ι ι ℝ)ᵀ *ᵥ x = (T : Matrix ι ι ℝ)ᵀ *ᵥ x' := add_right_cancel h
    have := congrArg (fun w => (↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ w) h'
    simpa [mulVec_mulVec, ← transpose_mul] using this
  · refine ⟨(↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (z - d), ?_⟩
    simp [mulVec_mulVec, ← transpose_mul]
  · obtain ⟨x, hx⟩ := hex
    rw [key1] at hx
    have h0 : 0 ≤ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    linarith
