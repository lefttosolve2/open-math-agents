import OMAStatements.S_mo_209778

open Matrix OMA.S_mo_209778

private def nilpotentBlock (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, z ^ 2; 0, 0]

private def leftVector : Fin 2 → ℂ := ![0, 1]
private def rightVector : Fin 2 → ℂ := ![1, 0]

private theorem vector_coordinates (z : ℂ) (x : Fin 2 → ℂ) :
    (nilpotentBlock z *ᵥ x) 0 = z ^ 2 * x 1 ∧
    (nilpotentBlock z *ᵥ x) 1 = 0 ∧
    ((nilpotentBlock z + vecMulVec leftVector rightVector) *ᵥ x) 0 = z ^ 2 * x 1 ∧
    ((nilpotentBlock z + vecMulVec leftVector rightVector) *ᵥ x) 1 = x 0 := by
  simp [nilpotentBlock, leftVector, rightVector, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

private theorem specRad_nilpotentBlock (z : ℂ) : specRad (nilpotentBlock z) = 0 := by
  have he (μ : ℂ) : IsEigenvalue (nilpotentBlock z) μ ↔ μ = 0 := by
    constructor
    · rintro ⟨x, hx, heq⟩
      by_contra hμ
      have he₁ := congrFun heq 1
      have hx₁ : x 1 = 0 := by
        rw [(vector_coordinates z x).2.1] at he₁
        exact (mul_eq_zero.mp he₁.symm).resolve_left hμ
      have he₀ := congrFun heq 0
      rw [(vector_coordinates z x).1, hx₁, mul_zero] at he₀
      have hx₀ : x 0 = 0 := (mul_eq_zero.mp he₀.symm).resolve_left hμ
      apply hx
      funext i
      fin_cases i
      · exact hx₀
      · exact hx₁
    · rintro rfl
      refine ⟨rightVector, ?_, ?_⟩
      · intro h
        have hh := congrFun h 0
        simp [rightVector] at hh
      · funext i
        fin_cases i
        · change (nilpotentBlock z *ᵥ rightVector) 0 = (0 : ℂ) * rightVector 0
          rw [(vector_coordinates z rightVector).1]
          simp [rightVector]
        · change (nilpotentBlock z *ᵥ rightVector) 1 = (0 : ℂ) * rightVector 1
          rw [(vector_coordinates z rightVector).2.1, zero_mul]
  unfold specRad
  simp only [he, exists_eq_left, norm_zero]
  change sSup ({0} : Set ℝ) = 0
  exact csSup_singleton 0

private theorem perturbed_bound (z : ℂ) :
    ‖z‖ ≤ specRad (nilpotentBlock z + vecMulVec leftVector rightVector) := by
  unfold specRad
  apply le_csSup
  · use ‖z‖
    rintro r ⟨μ, ⟨x, hx, heq⟩, rfl⟩
    have h₀ : z ^ 2 * x 1 = μ * x 0 :=
      (vector_coordinates z x).2.2.1.symm.trans (congrFun heq 0)
    have h₁ : x 0 = μ * x 1 :=
      (vector_coordinates z x).2.2.2.symm.trans (congrFun heq 1)
    have hn : x 1 ≠ 0 := by
      intro h
      apply hx
      funext i
      fin_cases i
      · simpa [h] using h₁
      · exact h
    have hs : z ^ 2 = μ ^ 2 := by
      apply mul_right_cancel₀ hn
      calc
        z ^ 2 * x 1 = μ * x 0 := h₀
        _ = μ ^ 2 * x 1 := by rw [h₁]; ring
    have hm : μ = z ∨ μ = -z := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs.symm with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases hm with rfl | rfl <;> simp
  · refine ⟨z, ⟨![z, 1], ?_, ?_⟩, rfl⟩
    · intro h
      have hh := congrFun h 1
      simp at hh
    · funext i
      fin_cases i
      · simp [(vector_coordinates z ![z, 1]).2.2.1, pow_two]
      · simp [(vector_coordinates z ![z, 1]).2.2.2]

theorem OMA.solution : type_of% @OMA.S_mo_209778.main := by
  rintro ⟨F, hF⟩
  have hu : euclNorm leftVector = 1 := by simp [euclNorm, leftVector, Fin.sum_univ_two]
  have hv : euclNorm rightVector = 1 := by simp [euclNorm, rightVector, Fin.sum_univ_two]
  let t := |F 0 1 1| + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h := hF 2 (nilpotentBlock (t : ℂ)) leftVector rightVector
  rw [specRad_nilpotentBlock, hu, hv] at h
  have hle := (perturbed_bound (t : ℂ)).trans h
  rw [Complex.norm_real, Real.norm_of_nonneg ht] at hle
  have hFle := le_abs_self (F 0 1 1)
  dsimp [t] at hle
  linarith
