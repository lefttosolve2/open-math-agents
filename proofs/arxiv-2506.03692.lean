import OMAStatements.S_arxiv_2506_03692

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main := by
  intro ι _ _ T a b0 b1 c0 c1 A0 A1 hA0 hA1 hex
  have hMinv : (T : Matrix ι ι ℝ) * (↑T⁻¹ : Matrix ι ι ℝ) = 1 := T.mul_inv
  have hMinvM : (↑T⁻¹ : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ) = 1 := T.inv_mul
  have hb1 : b1 = (T : Matrix ι ι ℝ) *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1) := by
    rw [mulVec_mulVec, hMinv, one_mulVec]
  have hb0 : b0 = (T : Matrix ι ι ℝ) *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b0) := by
    rw [mulVec_mulVec, hMinv, one_mulVec]
  have key : ∀ (u v : ι → ℝ), ((T : Matrix ι ι ℝ) *ᵥ u) ⬝ᵥ v =
      u ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ v) := by
    intro u v
    rw [dotProduct_mulVec, vecMul_transpose]
  have q1 : ∀ x : ι → ℝ, x ⬝ᵥ (A1 *ᵥ x) =
      ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) := by
    intro x
    rw [hA1, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have q0 : ∀ x : ι → ℝ, x ⬝ᵥ (A0 *ᵥ x) =
      ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ (diagonal a *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x)) := by
    intro x
    rw [hA0, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hsym : ∀ u v : ι → ℝ, u ⬝ᵥ (diagonal a *ᵥ v) = v ⬝ᵥ (diagonal a *ᵥ u) := by
    intro u v
    simp only [dotProduct, mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have id1 : ∀ x : ι → ℝ, x ⬝ᵥ (A1 *ᵥ x) + 2 * (b1 ⬝ᵥ x) + c1 =
      ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1) ⬝ᵥ
        ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1) -
      (((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1) ⬝ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1) - c1) := by
    intro x
    rw [q1]
    conv_lhs => rw [hb1, key]
    simp only [add_dotProduct, dotProduct_add]
    rw [dotProduct_comm ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1) ((T : Matrix ι ι ℝ)ᵀ *ᵥ x)]
    ring
  have id2 : ∀ x : ι → ℝ, x ⬝ᵥ (A0 *ᵥ x) + 2 * (b0 ⬝ᵥ x) + c0 =
      ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1) ⬝ᵥ
        (diagonal a *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1)) -
      2 * ((diagonal a *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1) - (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b0) ⬝ᵥ
        ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1)) +
      (((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1) ⬝ᵥ (diagonal a *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1)) -
        2 * (((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b0) ⬝ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1)) + c0) := by
    intro x
    rw [q0]
    conv_lhs => rw [hb0, key]
    set z := (T : Matrix ι ι ℝ)ᵀ *ᵥ x with hz
    set d := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1 with hd
    set e := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b0 with he
    simp only [mulVec_add, add_dotProduct, dotProduct_add, sub_dotProduct]
    have c1' : (diagonal a *ᵥ d) ⬝ᵥ z = z ⬝ᵥ (diagonal a *ᵥ d) := dotProduct_comm _ _
    have c2' : (diagonal a *ᵥ d) ⬝ᵥ d = d ⬝ᵥ (diagonal a *ᵥ d) := dotProduct_comm _ _
    have c3' : e ⬝ᵥ d = e ⬝ᵥ d := rfl
    have s1 : z ⬝ᵥ (diagonal a *ᵥ d) = d ⬝ᵥ (diagonal a *ᵥ z) := hsym z d
    linear_combination 2 * c1' + 2 * c2' + s1
  have hinvT : (↑T⁻¹ : Matrix ι ι ℝ)ᵀ * (T : Matrix ι ι ℝ)ᵀ = 1 := by
    rw [← transpose_mul, hMinv, transpose_one]
  have hTinvT : (T : Matrix ι ι ℝ)ᵀ * (↑T⁻¹ : Matrix ι ι ℝ)ᵀ = 1 := by
    rw [← transpose_mul, hMinvM, transpose_one]
  intro d e y c b k
  refine ⟨⟨?_, ?_⟩, ?_, fun x => ⟨id1 x, id2 x⟩⟩
  · intro x1 x2 h
    have h' : (T : Matrix ι ι ℝ)ᵀ *ᵥ x1 = (T : Matrix ι ι ℝ)ᵀ *ᵥ x2 := add_right_cancel h
    calc x1 = ((↑T⁻¹ : Matrix ι ι ℝ)ᵀ * (T : Matrix ι ι ℝ)ᵀ) *ᵥ x1 := by rw [hinvT, one_mulVec]
      _ = (↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x1) := (mulVec_mulVec _ _ _).symm
      _ = (↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x2) := by rw [h']
      _ = ((↑T⁻¹ : Matrix ι ι ℝ)ᵀ * (T : Matrix ι ι ℝ)ᵀ) *ᵥ x2 := mulVec_mulVec _ _ _
      _ = x2 := by rw [hinvT, one_mulVec]
  · intro w
    refine ⟨(↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (w - d), ?_⟩
    show (T : Matrix ι ι ℝ)ᵀ *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (w - d)) + d = w
    rw [mulVec_mulVec, hTinvT, one_mulVec]
    abel
  · obtain ⟨x0, hx0⟩ := hex
    have h := id1 x0
    rw [hx0] at h
    have hnn : 0 ≤ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x0 + (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1) ⬝ᵥ
        ((T : Matrix ι ι ℝ)ᵀ *ᵥ x0 + (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1) := by
      simp only [dotProduct]
      exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    show 0 ≤ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1) ⬝ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b1) - c1
    linarith
