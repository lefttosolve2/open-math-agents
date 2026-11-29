import OMAStatements.S_mo_286347

-- Problem mo-286347
-- Credit: @tarnhold

/-! Injective ring homomorphism `p ↦ !![p, p'; 0, p]` from `ℤ[X]` into `M_2(ℤ[X])`. -/

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_286347.main := by
  let f : Polynomial ℤ →+* Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
    { toFun := fun p => !![p, derivative p; 0, p]
      map_one' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
      map_mul' := fun p q => by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, derivative_mul, add_comm, mul_comm]
      map_zero' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_add' := fun p q => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [derivative_add] }
  refine ⟨Polynomial ℤ, inferInstance, inferInstance, 2, f, ?_, Polynomial.X, ?_⟩
  · intro p q heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) => M 0 0) heq
    simpa [f] using h00
  · intro hdiag
    have h01 : (f Polynomial.X) 0 1 = 0 := hdiag (by decide : (0 : Fin 2) ≠ 1)
    have h1 : (f Polynomial.X) 0 1 = 1 := by simp [f]
    rw [h1] at h01
    exact one_ne_zero h01
