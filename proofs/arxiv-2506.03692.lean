import OMAStatements.S_arxiv_2506_03692

-- Problem: An Efficient and Globally Optimal Algorithm for Nonconvex QCQP with One Equality Constraint
-- Upstream: formal-conjectures statements/arxiv-2506.03692.lean:0 (declaration OMA.S_arxiv_2506_03692.main)
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main := by
  intro ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ hA₀ hA₁ hfeas
  set d := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₁ with hd_def
  set e := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₀ with he_def
  have hb₁ : b₁ = (T : Matrix ι ι ℝ) *ᵥ d := by
    simp only [d, mulVec_mulVec, Units.mul_inv T, one_mulVec]
  have hb₀ : b₀ = (T : Matrix ι ι ℝ) *ᵥ e := by
    simp only [e, mulVec_mulVec, Units.mul_inv T, one_mulVec]
  have hdiag_sym : ∀ (u v : ι → ℝ), u ⬝ᵥ (diagonal a *ᵥ v) = v ⬝ᵥ (diagonal a *ᵥ u) := fun u v =>
    by rw [dotProduct_mulVec, ← mulVec_transpose (diagonal a) u, diagonal_transpose, dotProduct_comm]
  -- First equality (for all x): completing the square via change of variable y = Tᵀx + d
  have hfirst : ∀ x : ι → ℝ,
      x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ =
        ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) - (d ⬝ᵥ d - c₁) := by
    intro x
    have hq1 : x ⬝ᵥ (A₁ *ᵥ x) = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) :=
      by rw [hA₁, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    have hq2 : b₁ ⬝ᵥ x = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ d :=
      by rw [hb₁, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
    have hzd : ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) =
        ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) +
        2 * (((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ d) + d ⬝ᵥ d := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm d _]; ring
    linarith [hq1, hq2, hzd]
  -- Second equality (for all x): expanding in the y variable
  have hsecond : ∀ x : ι → ℝ,
      x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ =
        ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ (diagonal a *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d)) -
        2 * ((diagonal a *ᵥ d - e) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d)) +
        (d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀) := by
    intro x
    have hq3 : x ⬝ᵥ (A₀ *ᵥ x) =
        ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ (diagonal a *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x)) :=
      by rw [hA₀, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    have hq4 : b₀ ⬝ᵥ x = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ e :=
      by rw [hb₀, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
    set z := (T : Matrix ι ι ℝ)ᵀ *ᵥ x
    have hexp2 : (z + d) ⬝ᵥ (diagonal a *ᵥ (z + d)) =
        z ⬝ᵥ (diagonal a *ᵥ z) + 2 * (d ⬝ᵥ (diagonal a *ᵥ z)) + d ⬝ᵥ (diagonal a *ᵥ d) := by
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hdiag_sym d z]; ring
    have hexp3 : (diagonal a *ᵥ d - e) ⬝ᵥ (z + d) =
        d ⬝ᵥ (diagonal a *ᵥ z) - e ⬝ᵥ z + d ⬝ᵥ (diagonal a *ᵥ d) - e ⬝ᵥ d := by
      rw [sub_dotProduct, dotProduct_add, dotProduct_add,
          dotProduct_comm (diagonal a *ᵥ d) z, hdiag_sym z d,
          dotProduct_comm (diagonal a *ᵥ d) d]; ring
    linarith [hq3, hq4, hdiag_sym z d, hexp2, hexp3, dotProduct_comm e z]
  refine ⟨?_, ?_, ?_⟩
  · -- Bijectivity of y = Tᵀ·x + d (affine bijection since Tᵀ is invertible)
    constructor
    · intro x₁ x₂ h
      simp only at h
      have heq : (T : Matrix ι ι ℝ)ᵀ *ᵥ x₁ = (T : Matrix ι ι ℝ)ᵀ *ᵥ x₂ := add_right_cancel h
      have key := congr_arg ((↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ ·) heq
      simp only [mulVec_mulVec, ← transpose_mul, Units.mul_inv T, transpose_one, one_mulVec] at key
      exact key
    · intro z
      exact ⟨(↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (z - d), by
        simp only
        rw [mulVec_mulVec, ← transpose_mul,
            show (↑T⁻¹ : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ) = 1 from Units.inv_mul T,
            transpose_one, one_mulVec, sub_add_cancel]⟩
  · -- 0 ≤ c = d ⬝ᵥ d - c₁ (follows from feasibility: some y has ‖y‖² = c ≥ 0)
    obtain ⟨x₀, hx₀⟩ := hfeas
    have h := hfirst x₀
    rw [hx₀] at h
    have hnn : 0 ≤ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x₀ + d) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x₀ + d) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    linarith
  · -- The two algebraic equalities
    exact fun x => ⟨hfirst x, hsecond x⟩
