import OMAStatements.S_arxiv_2506_03692

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main := by
  intro ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ hA₀ hA₁ hfeas
  subst A₀ A₁
  let M := (T : Matrix ι ι ℝ)
  let R := (↑T⁻¹ : Matrix ι ι ℝ)
  let D := diagonal a
  let z := fun x ↦ Mᵀ *ᵥ x
  let d := R *ᵥ b₁
  let e := R *ᵥ b₀
  let y := fun x ↦ z x + d
  let c := d ⬝ᵥ d - c₁
  let b := D *ᵥ d - e
  let k := d ⬝ᵥ (D *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀
  change Function.Bijective y ∧ 0 ≤ c ∧ ∀ x,
    x ⬝ᵥ ((M * Mᵀ) *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = y x ⬝ᵥ y x - c ∧
    x ⬝ᵥ ((M * D * Mᵀ) *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ =
      y x ⬝ᵥ (D *ᵥ y x) - 2 * (b ⬝ᵥ y x) + k
  have hMR : M * R = 1 := T.val_inv
  have hRM : R * M = 1 := T.inv_val
  have hRtM : Rᵀ * Mᵀ = 1 := by rw [← transpose_mul, hMR, transpose_one]
  have hMtR : Mᵀ * Rᵀ = 1 := by rw [← transpose_mul, hRM, transpose_one]
  have hlin (x v : ι → ℝ) : x ⬝ᵥ (M *ᵥ v) = z x ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have h₁ (x : ι → ℝ) : b₁ ⬝ᵥ x = z x ⬝ᵥ d := by
    rw [← hlin, show M *ᵥ d = b₁ by simp [d, hMR], dotProduct_comm]
  have h₀ (x : ι → ℝ) : b₀ ⬝ᵥ x = z x ⬝ᵥ e := by
    rw [← hlin, show M *ᵥ e = b₀ by simp [e, hMR], dotProduct_comm]
  have hconstr (x : ι → ℝ) :
      x ⬝ᵥ ((M * Mᵀ) *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = y x ⬝ᵥ y x - c := by
    rw [← mulVec_mulVec, hlin, h₁]
    simp only [y, c, dotProduct_add, add_dotProduct, z]
    rw [dotProduct_comm d (Mᵀ *ᵥ x)]
    ring
  refine ⟨?_, ?_, fun x ↦ ⟨hconstr x, ?_⟩⟩
  · constructor
    · intro x x' he
      have hz : z x = z x' := add_right_cancel he
      have hx := congrArg (fun v ↦ Rᵀ *ᵥ v) hz
      simpa [z, hRtM] using hx
    · intro w
      refine ⟨Rᵀ *ᵥ (w - d), ?_⟩
      simp [y, z, hMtR]
  · obtain ⟨x, hx⟩ := hfeas
    have hy : 0 ≤ y x ⬝ᵥ y x := Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg _)
    have hh := hconstr x
    change x ⬝ᵥ ((M * Mᵀ) *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = 0 at hx
    linarith
  · have hsym : Dᵀ = D := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [D]
      · simp [D, diagonal, hij, Ne.symm hij]
    have hcross : z x ⬝ᵥ (D *ᵥ d) = d ⬝ᵥ (D *ᵥ z x) := by
      simpa only [hsym] using dotProduct_transpose_mulVec D (z x) d
    have hquad : x ⬝ᵥ ((M * D * Mᵀ) *ᵥ x) = z x ⬝ᵥ (D *ᵥ z x) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hlin]
    rw [hquad, h₀]
    simp only [y, k, b, dotProduct_add, add_dotProduct, mulVec_add, sub_dotProduct]
    rw [dotProduct_comm (D *ᵥ d) (z x), dotProduct_comm (D *ᵥ d) d,
      hcross, dotProduct_comm e (z x)]
    ring
