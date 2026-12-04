import OMAStatements.S_mo_134972

open Matrix Finset OMA.S_mo_134972

theorem OMA.solution : type_of% @OMA.S_mo_134972.main := by
  classical
  intro V _ _ A hsym _ hdiag
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    cases i <;> cases j <;> simp [weights, Matrix.transpose_apply, eq_comm, hsym.apply]
  · ext i j
    change (laplacian (weights A)) (some i) (some j) = A i j
    by_cases h : i = j
    · subst j
      simp only [laplacian, Fintype.sum_option, weights]
      have he (k : V) : (if i = k then 0 else -A i k) = (if i = k then A i i else 0) - A i k := by
        by_cases hk : i = k <;> simp [hk]
      simp_rw [he, sum_sub_distrib]
      simp
    · simp [laplacian, weights, h]
  · intro _ i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, adjugate_apply,
      Matrix.det_apply (A.updateRow j (Pi.single i 1)), sum_filter]
    refine congrArg (fun z : ℝ => A.det⁻¹ * z) ?_
    refine sum_congr (s₁ := (univ : Finset (Equiv.Perm V))) rfl fun σ _ => ?_
    by_cases h : σ i = j
    · rw [if_pos h, ← univ.prod_erase_mul _ (mem_univ i)]
      have hf : (A.updateRow j (Pi.single i 1)) (σ i) i = 1 := by simp [h]
      rw [hf, mul_one]
      congr 1
      refine prod_congr rfl fun k hk => ?_
      have hk' : σ k ≠ j := fun he => (mem_erase.mp hk).1 (σ.injective (he.trans h.symm))
      rw [Matrix.updateRow_ne hk']
    · rw [if_neg h]
      let k := σ.symm j
      have hk : k ≠ i := fun he => h ((congrArg σ he).symm.trans (σ.apply_symm_apply j))
      have hzero : (A.updateRow j (Pi.single i 1)) (σ k) k = 0 := by
        rw [show σ k = j from σ.apply_symm_apply j, Matrix.updateRow_self]
        simp [Pi.single, Function.update, hk]
      rw [← univ.prod_erase_mul _ (mem_univ k), hzero, mul_zero, smul_zero]
