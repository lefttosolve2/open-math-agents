import OMAStatements.S_mo_429481

open Matrix OMA.S_mo_429481

private theorem gram (x : Fin 3 → ℝ)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) :
    (frame x)ᵀ * frame x = (1 + x 2 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first
    | (ring; done)
    | linear_combination (x 0 ^ 2 + x 1 ^ 2 - 1) * hx
    | linear_combination hx

private theorem tangent_cols (x : Fin 3 → ℝ)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (v : Fin 4 → ℝ) :
    tangentPair x (frame x *ᵥ v) := by
  unfold tangentPair
  simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  constructor
  · linear_combination (-(x 0) * v 0 + x 1 * v 1) * hx
  · linear_combination (-(x 1) * v 0 - x 0 * v 1) * hx

private theorem reconstruction (x : Fin 3 → ℝ) (w : Fin 6 → ℝ)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hw : tangentPair x w) :
    frame x *ᵥ ((frame x)ᵀ *ᵥ w) = (1 + x 2 ^ 2) • w := by
  obtain ⟨h₁, h₂⟩ := hw
  funext i
  fin_cases i <;>
    simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · linear_combination
      (x 0 * (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) - w 4) * hx -
        (1 + x 2^2) * x 0 * h₁
  · linear_combination
      (x 1 * (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) + w 3) * hx -
        (1 + x 2^2) * x 1 * h₁
  · linear_combination
      (x 2 * (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) + w 2) * hx -
        (1 + x 2^2) * x 2 * h₁
  · linear_combination
      (x 0 * (x 0 * w 3 + x 1 * w 4 + x 2 * w 5) + w 1) * hx -
        (1 + x 2^2) * x 0 * h₂
  · linear_combination
      (x 1 * (x 0 * w 3 + x 1 * w 4 + x 2 * w 5) - w 0) * hx -
        (1 + x 2^2) * x 1 * h₂
  · linear_combination
      (x 2 * (x 0 * w 3 + x 1 * w 4 + x 2 * w 5) + w 5) * hx -
        (1 + x 2^2) * x 2 * h₂

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_429481.main := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [frame] <;> fun_prop
  · intro x hx
    refine ⟨tangent_cols x hx, ?_⟩
    intro w hw
    let C := 1 + x 2 ^ 2
    have hc : C ≠ 0 := by dsimp [C]; positivity
    refine ⟨C⁻¹ • ((frame x)ᵀ *ᵥ w), ?_, ?_⟩
    · change frame x *ᵥ (C⁻¹ • ((frame x)ᵀ *ᵥ w)) = w
      rw [mulVec_smul, reconstruction x w hx hw]
      change C⁻¹ • (C • w) = w
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    · intro v hv
      rw [← hv, mulVec_mulVec, gram x hx]
      change v = C⁻¹ • ((C • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ v)
      rw [smul_mulVec, one_mulVec, smul_smul, inv_mul_cancel₀ hc, one_smul]
