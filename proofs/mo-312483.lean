import OMAStatements.S_mo_312483

open scoped BigOperators Matrix
open OMA.S_mo_312483

theorem OMA.solution : type_of% @OMA.S_mo_312483.main := by
  intro d A B hAB hBA
  let ones : Fin d → ℤ := fun _ => 1
  have coordinates (x : Fin d → ℤ) (M : Matrix (Fin d) (Fin d) ℤ) :
      x ᵥ* M = ∑ j, x j • M j := by
    funext i
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have undo (y : Fin d → ℤ) : (y ᵥ* A) ᵥ* B = y := by
    rw [Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one]
  have redo (x : Fin d → ℤ) : (x ᵥ* B) ᵥ* A = x := by
    rw [Matrix.vecMul_vecMul, hBA, Matrix.vecMul_one]
  have row_coordinates (j : Fin d) : B j ᵥ* A = (1 : Matrix (Fin d) (Fin d) ℤ) j :=
    congrArg (fun M : Matrix (Fin d) (Fin d) ℤ => M j) hBA
  have mem_iff (y : Fin d → ℤ) : dualLattice A y ↔ ∀ j, 0 ≤ (y ᵥ* A) j := by
    have cast_coordinate (j : Fin d) :
        (((fun i => (y i : ℝ)) ᵥ* realMatrix A) j) = ((y ᵥ* A) j : ℝ) := by
      simp [Matrix.vecMul, dotProduct, realMatrix]
    unfold dualLattice
    simp only [Matrix.dotProduct_mulVec]
    constructor
    · intro hy j
      have hj := hy (Pi.single j 1) (by
        intro i
        by_cases h : i = j <;> simp [h])
      rw [dotProduct_single_one, cast_coordinate] at hj
      exact_mod_cast hj
    · intro hy x hx
      unfold dotProduct
      exact Finset.sum_nonneg fun j _ => by
        rw [cast_coordinate]
        exact mul_nonneg (by exact_mod_cast hy j) (hx j)
  refine ⟨B, A *ᵥ ones, ?_, ?_⟩
  · intro j
    constructor
    · rw [mem_iff, row_coordinates]
      intro i
      by_cases h : j = i <;> simp [Matrix.one_apply, h]
    · rw [dotProduct_comm, Matrix.dotProduct_mulVec, row_coordinates]
      simp [dotProduct, Matrix.one_apply, ones]
  · intro y
    rw [mem_iff]
    constructor
    · intro hy
      refine ⟨fun j => ((y ᵥ* A) j).toNat, ?_⟩
      simpa only [Int.toNat_of_nonneg (hy _)] using
        (undo y).symm.trans (coordinates (y ᵥ* A) B)
    · rintro ⟨c, rfl⟩
      rw [← coordinates (fun j => (c j : ℤ)) B, redo]
      intro j
      exact Int.natCast_nonneg _
