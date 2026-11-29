import OMAStatements.S_mo_499861

open Matrix

instance OMA.instLR (n : ℕ) : LieRing (Matrix (Fin (n+1)) (Fin (n+1)) ℝ) := LieRing.ofAssociativeRing
instance OMA.instLA (n : ℕ) : LieAlgebra ℝ (Matrix (Fin (n+1)) (Fin (n+1)) ℝ) := LieAlgebra.ofAssociativeAlgebra

abbrev OMA.BB (n : ℕ) (i j : Fin (n+1)) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.single i j 1 - Matrix.single j i 1

theorem OMA.decomp (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    A - Aᵀ = ∑ i, ∑ j, A i j • OMA.BB n i j := by
  have e := Matrix.matrix_eq_sum_single A
  have e2 : Aᵀ = ∑ i, ∑ j, Matrix.single j i (A i j) := by
    conv_lhs => rw [e]
    simp [Matrix.transpose_sum]
  rw [e2]
  conv_lhs => lhs; rw [e]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [OMA.BB, smul_sub, Matrix.smul_single]

theorem OMA.brk (n : ℕ) (i j : Fin (n+1)) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    ⁅OMA.BB n i 0, OMA.BB n 0 j⁆ = OMA.BB n i j := by
  rw [Ring.lie_def]
  simp [OMA.BB, mul_sub, sub_mul, Matrix.single_mul_single_of_ne, hi, hj, hij, hi.symm, hj.symm, hij.symm]

theorem OMA.solution : type_of% @OMA.S_mo_499861.main := by
  intro n
  change LieSubalgebra.lieSpan ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      {X | ∃ k : Fin (n + 1), k ≠ 0 ∧ X = Matrix.single 0 k 1 - Matrix.single k 0 1}
      = LieAlgebra.Orthogonal.so (Fin (n + 1)) ℝ
  apply le_antisymm
  · rw [LieSubalgebra.lieSpan_le]
    rintro X ⟨k, -, rfl⟩
    simp [LieAlgebra.Orthogonal.mem_so]
  · intro A hA
    rw [LieAlgebra.Orthogonal.mem_so] at hA
    set L := LieSubalgebra.lieSpan ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      {X | ∃ k : Fin (n + 1), k ≠ 0 ∧ X = Matrix.single 0 k 1 - Matrix.single k 0 1} with hL
    have g0 : ∀ k : Fin (n+1), k ≠ 0 → OMA.BB n 0 k ∈ L := fun k hk =>
      LieSubalgebra.subset_lieSpan ⟨k, hk, rfl⟩
    have g1 : ∀ k : Fin (n+1), k ≠ 0 → OMA.BB n k 0 ∈ L := fun k hk => by
      have : OMA.BB n k 0 = - OMA.BB n 0 k := by simp [OMA.BB]
      rw [this]; exact neg_mem (g0 k hk)
    have g : ∀ i j : Fin (n+1), OMA.BB n i j ∈ L := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [OMA.BB]
      by_cases hi : i = 0
      · subst hi; exact g0 j (Ne.symm hij)
      by_cases hj : j = 0
      · subst hj; exact g1 i hi
      rw [← OMA.brk n i j hi hj hij]
      exact L.lie_mem (g1 i hi) (g0 j hj)
    have h : A = (1/2 : ℝ) • (A - Aᵀ) := by
      rw [hA]; ext a b; simp; ring
    rw [h, OMA.decomp]
    refine L.smul_mem _ (sum_mem fun i _ => sum_mem fun j _ => L.smul_mem _ (g i j))
