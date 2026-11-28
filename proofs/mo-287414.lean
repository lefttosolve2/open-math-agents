import OMAStatements.S_mo_287414

open Matrix

namespace OMA_mo_287414_Proof

private def A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
private def B₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
private def B₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

private lemma A_sq : A ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

private lemma B₁_sq : B₁ * B₁ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B₁, Matrix.mul_apply, Fin.sum_univ_two]

private lemma B₂_sq : B₂ * B₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B₂, Matrix.mul_apply, Fin.sum_univ_two]

private lemma schur_A : OMA.S_mo_287414.SchurStable A := by
  intro z hz
  have hcp : (A.map (algebraMap ℝ ℂ)).charpoly = Polynomial.X ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    simp [A, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
  rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_X, sq] at hz
  have hz0 : z = 0 := mul_self_eq_zero.mp hz
  simp [hz0]

private lemma rank_of_sq_eq_one (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B * B = 1) :
    B.rank = 2 := by
  have hsurj : Function.Surjective B.mulVecLin := by
    intro v
    refine ⟨B *ᵥ v, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]

private lemma reach_rank_of_sq_eq_one (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B * B = 1) :
    (OMA.S_mo_287414.reach A B).rank = 2 := by
  have hsurj : Function.Surjective (OMA.S_mo_287414.reach A B).mulVecLin := by
    intro v
    refine ⟨fun p => if p.1 = 0 then (B *ᵥ v) p.2 else 0, ?_⟩
    rw [Matrix.mulVecLin_apply]
    have h_eq : (OMA.S_mo_287414.reach A B) *ᵥ (fun p => if p.1 = 0 then (B *ᵥ v) p.2 else 0) =
        B *ᵥ (B *ᵥ v) := by
      ext i
      change ∑ p : Fin 2 × Fin 2,
          (A ^ (p.1 : ℕ) * B) i p.2 * (if p.1 = 0 then (B *ᵥ v) p.2 else 0) =
        ∑ j : Fin 2, B i j * (B *ᵥ v) j
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp
    rw [h_eq, Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]

private lemma sum_eq :
    (∑' k : ℕ, A ^ k * B₁ * B₂ᵀ * (Aᵀ) ^ k) = !![1, 0; 0, 0] := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B₁, B₂, Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
  · intro k hk
    have hk2 : 2 ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      omega
    have hAk : A ^ k = 0 := by
      have : k = 2 + (k - 2) := by omega
      rw [this, pow_add, A_sq, zero_mul]
    simp [hAk]

end OMA_mo_287414_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287414.main) := by
  intro h
  have hdet := h 2 2 OMA_mo_287414_Proof.A OMA_mo_287414_Proof.A
    OMA_mo_287414_Proof.B₁ OMA_mo_287414_Proof.B₂
    OMA_mo_287414_Proof.schur_A OMA_mo_287414_Proof.schur_A
    (OMA_mo_287414_Proof.rank_of_sq_eq_one _ OMA_mo_287414_Proof.B₁_sq)
    (OMA_mo_287414_Proof.rank_of_sq_eq_one _ OMA_mo_287414_Proof.B₂_sq)
    (OMA_mo_287414_Proof.reach_rank_of_sq_eq_one _ OMA_mo_287414_Proof.B₁_sq)
    (OMA_mo_287414_Proof.reach_rank_of_sq_eq_one _ OMA_mo_287414_Proof.B₂_sq)
  rw [OMA_mo_287414_Proof.sum_eq] at hdet
  exact hdet (by simp [Matrix.det_fin_two])
