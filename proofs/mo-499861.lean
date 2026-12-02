import OMAStatements.S_mo_499861
import Mathlib

open Matrix
local instance OMA.lr (m : ℕ) : LieRing (Matrix (Fin m) (Fin m) ℝ) := LieRing.ofAssociativeRing
local instance OMA.la (m : ℕ) : LieAlgebra ℝ (Matrix (Fin m) (Fin m) ℝ) := LieAlgebra.ofAssociativeAlgebra

theorem OMA.mem_so_iff' (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    A ∈ LieAlgebra.Orthogonal.so (Fin (n + 1)) ℝ ↔ Aᵀ = -A := by
  rw [LieAlgebra.Orthogonal.so, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  simp [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]

theorem OMA.solution : type_of% @OMA.S_mo_499861.main := by
  intro n
  apply le_antisymm
  · rw [LieSubalgebra.lieSpan_le]
    rintro X ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, OMA.mem_so_iff']
    simp [Matrix.transpose_sub, Matrix.transpose_single]
  · intro A hA
    rw [OMA.mem_so_iff'] at hA
    set L := @LieSubalgebra.lieSpan ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) _
      LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
      {X | ∃ k : Fin (n + 1), k ≠ 0 ∧ X = Matrix.single 0 k 1 - Matrix.single k 0 1} with hL
    have gen : ∀ k : Fin (n+1), k ≠ 0 → (Matrix.single 0 k 1 - Matrix.single k 0 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∈ L :=
      fun k hk => LieSubalgebra.subset_lieSpan ⟨k, hk, rfl⟩
    have key : ∀ i j : Fin (n+1), (Matrix.single i j 1 - Matrix.single j i 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∈ L := by
      intro i j
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; simp
        · exact gen j hj
      · by_cases hj : j = 0
        · subst hj
          have e : (Matrix.single i 0 1 - Matrix.single 0 i 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = -(Matrix.single 0 i 1 - Matrix.single i 0 1) := by abel
          rw [e]; exact L.neg_mem (gen i hi)
        · by_cases hij : i = j
          · subst hij; simp
          · have e : (Matrix.single i j 1 - Matrix.single j i 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = -⁅(Matrix.single 0 i 1 - Matrix.single i 0 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), (Matrix.single 0 j 1 - Matrix.single j 0 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)⁆ := by
              rw [LieRing.of_associative_ring_bracket]
              simp [sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne,
                hi, hj, hij, Ne.symm hij, Ne.symm hi, Ne.symm hj]
              abel
            rw [e]; exact L.neg_mem (L.lie_mem (gen i hi) (gen j hj))
    have h2 : A = (1/2 : ℝ) • ∑ i, ∑ j, A i j • (Matrix.single i j 1 - Matrix.single j i 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
      ext a b
      have hab : A b a = - A a b := by
        have := congrFun (congrFun hA a) b
        simpa using this
      simp [Matrix.sum_apply, Matrix.single_apply, Finset.sum_sub_distrib, smul_sub, ite_and, hab, eq_comm (a := a), eq_comm (a := b)]
      ring
    rw [h2]
    refine L.smul_mem _ (L.sum_mem fun i _ => L.sum_mem fun j _ => L.smul_mem _ (key i j))
