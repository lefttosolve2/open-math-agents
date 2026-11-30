import OMAStatements.S_mo_134972

open Matrix Finset OMA.S_mo_134972

theorem OMA.solution : type_of% @OMA.S_mo_134972.main := by
  intro V _ _ A hA _ _
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    cases i with
    | none => cases j <;> rfl
    | some i =>
      cases j with
      | none => rfl
      | some j =>
        have h : A j i = A i j := congrFun (congrFun hA i) j
        simp [weights, eq_comm, h]
  · ext i j
    by_cases h : i = j
    · subst j
      simp only [submatrix_apply, laplacian, Fintype.sum_option, weights]
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    · simp [laplacian, weights, h]
  · intro hdet i j
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
    congr 1
    rw [Matrix.adjugate_apply, Matrix.det_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    by_cases hσ : σ i = j
    · rw [if_pos hσ]
      simp only [hσ, Matrix.updateRow_self, Pi.single_eq_same, mul_one]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      exact congrFun (Matrix.updateRow_ne (M := A) (b := Pi.single i 1)
        (fun h => (Finset.mem_erase.mp hk).1 (σ.injective (h.trans hσ.symm)))) k
    · rw [if_neg hσ]
      simp only [Matrix.updateRow_ne hσ]
      have hval : (A.updateRow j (Pi.single i 1)) (σ (σ.symm j)) (σ.symm j) = 0 := by
        rw [σ.apply_symm_apply, Matrix.updateRow_self, Pi.single_eq_of_ne]
        exact fun he => hσ (by rw [← he, σ.apply_symm_apply])
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr
        ⟨fun he => hσ (by rw [← he, σ.apply_symm_apply]), Finset.mem_univ _⟩), hval,
        mul_zero, zero_mul, smul_zero]
