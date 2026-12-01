import OMAStatements.S_arxiv_2506_03692

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main := by
  intro ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ h₀ h₁ hfeas
  subst A₀
  subst A₁
  dsimp only
  let M : Matrix ι ι ℝ := T
  let N : Matrix ι ι ℝ := ↑T⁻¹
  have hMN : M * N = 1 := T.mul_inv
  have hNM : N * M = 1 := T.inv_mul
  change _ ∧ _ ∧ (∀ x, _)
  have linear (b x : ι → ℝ) : b ⬝ᵥ x = (N *ᵥ b) ⬝ᵥ (Mᵀ *ᵥ x) := by
    rw [dotProduct_transpose_mulVec, mulVec_mulVec, hMN, one_mulVec, dotProduct_comm]
  have constraint (x : ι → ℝ) :
      x ⬝ᵥ ((M * Mᵀ) *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ =
        (Mᵀ *ᵥ x + N *ᵥ b₁) ⬝ᵥ (Mᵀ *ᵥ x + N *ᵥ b₁) -
          ((N *ᵥ b₁) ⬝ᵥ (N *ᵥ b₁) - c₁) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, linear b₁ x]
    rw [add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (Mᵀ *ᵥ x) (N *ᵥ b₁)]
    ring
  refine ⟨⟨?_, ?_⟩, ?_, fun x => ⟨constraint x, ?_⟩⟩
  · intro x z h
    change Mᵀ *ᵥ x + N *ᵥ b₁ = Mᵀ *ᵥ z + N *ᵥ b₁ at h
    have ht : Nᵀ * Mᵀ = 1 := by rw [← transpose_mul, hMN, transpose_one]
    simpa only [mulVec_mulVec, ht, one_mulVec] using
      congrArg (fun v => Nᵀ *ᵥ v) (add_right_cancel h)
  · intro z
    refine ⟨Nᵀ *ᵥ (z - N *ᵥ b₁), ?_⟩
    have ht : Mᵀ * Nᵀ = 1 := by rw [← transpose_mul, hNM, transpose_one]
    change Mᵀ *ᵥ (Nᵀ *ᵥ (z - N *ᵥ b₁)) + N *ᵥ b₁ = z
    rw [mulVec_mulVec, ht, one_mulVec, sub_add_cancel]
  · obtain ⟨x, hx⟩ := hfeas
    have he := (constraint x).symm.trans hx
    have hn : 0 ≤ (Mᵀ *ᵥ x + N *ᵥ b₁) ⬝ᵥ (Mᵀ *ᵥ x + N *ᵥ b₁) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  · change x ⬝ᵥ ((M * diagonal a * Mᵀ) *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ =
      (Mᵀ *ᵥ x + N *ᵥ b₁) ⬝ᵥ (diagonal a *ᵥ (Mᵀ *ᵥ x + N *ᵥ b₁)) -
        2 * ((diagonal a *ᵥ (N *ᵥ b₁) - N *ᵥ b₀) ⬝ᵥ (Mᵀ *ᵥ x + N *ᵥ b₁)) +
        ((N *ᵥ b₁) ⬝ᵥ (diagonal a *ᵥ (N *ᵥ b₁)) - 2 * ((N *ᵥ b₀) ⬝ᵥ (N *ᵥ b₁)) + c₀)
    rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x M,
      ← mulVec_transpose, linear b₀ x]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, sub_dotProduct]
    have hsym : (N *ᵥ b₁) ⬝ᵥ (diagonal a *ᵥ (Mᵀ *ᵥ x)) =
        (Mᵀ *ᵥ x) ⬝ᵥ (diagonal a *ᵥ (N *ᵥ b₁)) := by
      simpa only [diagonal_transpose] using
        dotProduct_transpose_mulVec (diagonal a) (N *ᵥ b₁) (Mᵀ *ᵥ x)
    rw [hsym, dotProduct_comm (Mᵀ *ᵥ x) (diagonal a *ᵥ (N *ᵥ b₁)),
      dotProduct_comm (diagonal a *ᵥ (N *ᵥ b₁)) (N *ᵥ b₁)]
    ring
