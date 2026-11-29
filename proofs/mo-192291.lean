import OMAStatements.S_mo_192291

open Matrix
open scoped Kronecker BigOperators

private lemma posSemidef_factor {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, K = U * Uᵀ := by
  let U₀ : Matrix (Fin n) (Fin n) ℝ := hK.isHermitian.eigenvectorUnitary
  let d : Fin n → ℝ := fun i => Real.sqrt (hK.isHermitian.eigenvalues i)
  refine ⟨U₀ * diagonal d, ?_⟩
  have hspec := hK.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hstar : star U₀ = U₀ᵀ := by
    ext i j; simp
  have hd_mul : diagonal d * (diagonal d)ᵀ = diagonal hK.isHermitian.eigenvalues := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hK.eigenvalues_nonneg i)
  calc
    K = U₀ * diagonal (RCLike.ofReal ∘ hK.isHermitian.eigenvalues) * star U₀ := hspec
    _ = U₀ * diagonal hK.isHermitian.eigenvalues * U₀ᵀ := by
      simp [U₀, hstar]
    _ = U₀ * (diagonal d * (diagonal d)ᵀ) * U₀ᵀ := by rw [hd_mul]
    _ = (U₀ * diagonal d) * (U₀ * diagonal d)ᵀ := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_192291.main := by
  intro n m K₁ K₂ hK₁ hK₂
  constructor
  · obtain ⟨U, hU⟩ := posSemidef_factor K₁ hK₁
    obtain ⟨V, hV⟩ := posSemidef_factor K₂ hK₂
    exact ⟨U, V, hU, hV⟩
  · intro r s U V h₁ h₂ w _hw
    let P : Matrix (Fin n × Fin m) (Fin r × Fin s) ℝ := U ⊗ₖ V
    let Q : Matrix (Fin r × Fin s) (Fin n × Fin m) ℝ := Pᵀ * diagonal w
    have hPT : Pᵀ = Uᵀ ⊗ₖ Vᵀ := by
      ext a b
      simp [P, Matrix.kroneckerMap_apply]
    have hB : (K₁ ⊗ₖ K₂) * diagonal w = P * Q := by
      rw [h₁, h₂, Matrix.mul_kronecker_mul U Uᵀ V Vᵀ, ← hPT]
      change (P * Pᵀ) * diagonal w = P * (Pᵀ * diagonal w)
      rw [Matrix.mul_assoc]
    have hH : OMA.S_mo_192291.weightedGram U V w = Q * P := by
      ext a b
      simp only [OMA.S_mo_192291.weightedGram, Matrix.of_apply]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hQ : Q a i = P i a * w i := by
        dsimp only [Q]
        rw [Matrix.mul_diagonal]
        rfl
      rw [hQ]
      simp only [P, Matrix.kroneckerMap_apply]
    refine ⟨?_, ?_⟩
    · rw [hB, hH, add_comm (P * Q) 1, add_comm (Q * P) 1]
      exact Matrix.det_one_add_mul_comm P Q
    · intro hle
      rw [hB, hH]
      have hcard : Fintype.card (Fin r × Fin s) ≤ Fintype.card (Fin n × Fin m) := by
        simpa [Fintype.card_prod, Fintype.card_fin] using hle
      have hch := Matrix.charpoly_mul_comm_of_le P Q hcard
      simpa [Fintype.card_prod, Fintype.card_fin] using hch
