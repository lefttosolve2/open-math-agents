import OMAStatements.S_mo_277912

open Matrix
open scoped Matrix

namespace OMA.S_mo_277912

private theorem det_eq_blockDet {n r : ℕ} (A : Matrix (Idx n r) (Idx n r) ℂ)
    (hz : ∀ i j, ¬ Allowed i j → A i j = 0) : A.det = blockDet A := by
  classical
  rw [Matrix.det_apply', blockDet]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro σ _ hσ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hσ
  obtain ⟨k, hk⟩ := hσ
  rw [Finset.prod_eq_zero (f := fun k => A (σ k) k) (Finset.mem_univ k) (hz _ _ hk), mul_zero]

private theorem norm_adjugate_le {n r : ℕ} (A : Matrix (Idx n r) (Idx n r) ℂ)
    (hz : ∀ i j, ¬ Allowed i j → A i j = 0) (i j : Idx n r) :
    ‖A.adjugate i j‖ ≤ cofactorBound A i j := by
  classical
  rw [adjugate_apply, Matrix.det_apply', cofactorBound]
  have hzero (σ : Equiv.Perm (Idx n r)) (hσ : ¬ Matches i j σ) :
      ∏ k, A.updateRow j (Pi.single i 1) (σ k) k = 0 := by
    unfold Matches at hσ
    push Not at hσ
    obtain ⟨k, hk⟩ := hσ
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    by_cases h : σ k = j
    · simp only [h, if_true] at hk
      simp [h, Matrix.updateRow_self, Pi.single_eq_of_ne hk]
    · simp only [h, if_false] at hk
      rw [Matrix.updateRow_ne h, hz _ _ hk]
  rw [← Finset.sum_subset (Finset.filter_subset (Matches i j) Finset.univ)
    (fun σ _ hσ => by
      rw [hzero σ (by simpa using hσ), mul_zero])]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ hσ => ?_)
  have hm : Matches i j σ := (Finset.mem_filter.mp hσ).2
  have hσi : σ i = j := by
    have hs := σ.apply_symm_apply j
    have hi : σ.symm j = i := by
      simpa [hs] using hm (σ.symm j)
    rwa [hi] at hs
  have hprod : ∏ k, A.updateRow j (Pi.single i 1) (σ k) k =
      ∏ k ∈ Finset.univ.erase i, A (σ k) k := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [hσi, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
    apply Finset.prod_congr rfl
    intro k hk
    have hn : σ k ≠ j := fun h =>
      (Finset.ne_of_mem_erase hk) (σ.injective (h.trans hσi.symm))
    rw [Matrix.updateRow_ne hn]
  rw [hprod, norm_mul, norm_prod]
  have hsign : ‖(((σ.sign : ℤ) : ℂ))‖ = 1 := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rw [hsign, one_mul]

end OMA.S_mo_277912

open OMA.S_mo_277912

theorem OMA.solution : type_of% @OMA.S_mo_277912.main := by
  classical
  intro n r A hz hdet
  unfold frobeniusNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, norm_mul,
    norm_inv, mul_comm, ← div_eq_mul_inv, ← det_eq_blockDet A hz]
  exact div_le_div_of_nonneg_right (norm_adjugate_le A hz i j) (norm_nonneg _)
