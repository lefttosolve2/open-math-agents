import OMAStatements.S_arxiv_1903_07042

open Matrix

namespace OMA.X_arxiv_1903_07042

private theorem solveMulVec {i : Type*} [Fintype i] [DecidableEq i] (M : Matrix i i ℝ)
    (hM : IsUnit M.det) (x y : i → ℝ) : M *ᵥ x = y ↔ x = M⁻¹ *ᵥ y := by
  constructor
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]

end OMA.X_arxiv_1903_07042

open OMA.X_arxiv_1903_07042 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_07042.main := by
  intro d a m S A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ D hS hA x dx w u y
  dsimp only
  have hsolve : (0 = A₂₁ *ᵥ x + A₂₂ *ᵥ w + B₂ *ᵥ u) ↔
      w = -(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u)) := by
    rw [← mulVec_neg, ← solveMulVec A₂₂ hA]
    constructor <;> intro h
    · have h' := congrArg (fun v => v - A₂₁ *ᵥ x - B₂ *ᵥ u) h
      calc
        A₂₂ *ᵥ w = (A₂₁ *ᵥ x + A₂₂ *ᵥ w + B₂ *ᵥ u) - A₂₁ *ᵥ x - B₂ *ᵥ u := by abel
        _ = 0 - A₂₁ *ᵥ x - B₂ *ᵥ u := h'.symm
        _ = _ := by abel
    · rw [h]
      abel
  rw [hsolve,solveMulVec S hS]
  constructor <;> rintro ⟨hx,hw,hy⟩ <;> refine ⟨?_,hw,?_⟩
  all_goals
    simp only [hw,sub_mulVec,← mulVec_mulVec,mulVec_add,mulVec_neg,mulVec_sub] at *
  · rw [hx]
    abel
  · rw [hy]
    abel
  · rw [hx]
    abel
  · rw [hy]
    abel
