import OMAStatements.S_arxiv_2506_03692

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main := by
  intro ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ hA₀ hA₁ hex
  dsimp only
  set M : Matrix ι ι ℝ := (T : Matrix ι ι ℝ)
  set Mi : Matrix ι ι ℝ := (↑T⁻¹ : Matrix ι ι ℝ)
  have hMMi : M * Mi = 1 := T.mul_inv
  have hMiM : Mi * M = 1 := T.inv_mul
  set d := Mi *ᵥ b₁ with hd
  set e := Mi *ᵥ b₀ with he
  have hTd : M *ᵥ d = b₁ := by rw [hd, mulVec_mulVec, hMMi, one_mulVec]
  have hTe : M *ᵥ e = b₀ := by rw [he, mulVec_mulVec, hMMi, one_mulVec]
  have key : ∀ x : ι → ℝ,
      x ⬝ᵥ (A₁ *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) ∧
      b₁ ⬝ᵥ x = d ⬝ᵥ (Mᵀ *ᵥ x) ∧
      x ⬝ᵥ (A₀ *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (diagonal a *ᵥ (Mᵀ *ᵥ x)) ∧
      b₀ ⬝ᵥ x = e ⬝ᵥ (Mᵀ *ᵥ x) := by
    intro x
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hA₁, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    · rw [← hTd, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
        dotProduct_comm]
    · rw [hA₀, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    · rw [← hTe, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
        dotProduct_comm]
  have sym : ∀ v w : ι → ℝ, v ⬝ᵥ (diagonal a *ᵥ w) = w ⬝ᵥ (diagonal a *ᵥ v) := by
    intro v w
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  refine ⟨⟨?_, ?_⟩, ?_, fun x => ⟨?_, ?_⟩⟩
  · intro x₁ x₂ h
    have h' : Mᵀ *ᵥ x₁ = Mᵀ *ᵥ x₂ := add_right_cancel h
    have := congrArg (fun v => Miᵀ *ᵥ v) h'
    simp only [mulVec_mulVec, ← transpose_mul, hMMi, transpose_one, one_mulVec] at this
    exact this
  · intro z
    refine ⟨Miᵀ *ᵥ (z - d), ?_⟩
    simp only [mulVec_mulVec, ← transpose_mul, hMiM, transpose_one, one_mulVec]
    abel
  · obtain ⟨x, hx⟩ := hex
    obtain ⟨k1, k2, _, _⟩ := key x
    rw [k1, k2] at hx
    set u := Mᵀ *ᵥ x
    have : (u + d) ⬝ᵥ (u + d) = d ⬝ᵥ d - c₁ := by
      simp only [dotProduct_add, add_dotProduct, dotProduct_comm u d]
      linarith
    rw [← this]
    simp only [dotProduct, ← sq]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  · obtain ⟨k1, k2, _, _⟩ := key x
    rw [k1, k2]
    simp only [dotProduct_add, add_dotProduct, dotProduct_comm (Mᵀ *ᵥ x) d]
    ring
  · obtain ⟨_, _, k3, k4⟩ := key x
    rw [k3, k4]
    set u := Mᵀ *ᵥ x
    simp only [mulVec_add, dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub]
    rw [sym d u, dotProduct_comm (diagonal a *ᵥ d) u, dotProduct_comm (diagonal a *ᵥ d) d,
      dotProduct_comm e d]
    ring
