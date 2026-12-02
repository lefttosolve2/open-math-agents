import OMAStatements.S_mo_143399
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_143399.main := by
  intro K _ h2 a b t α ha hb h
  have h' : b = α^2 - a*t^2 := by linear_combination -h
  subst b
  let F : QuaternionAlgebra K a 0 (α^2-a*t^2) → Matrix (Fin 2) (Fin 2) K := fun q =>
    !![q.re + α * q.imJ + a*t*q.imK, a*q.imI - a*t*q.imJ - a*α*q.imK;
       q.imI + t*q.imJ + α*q.imK, q.re - α*q.imJ - a*t*q.imK]
  let f : QuaternionAlgebra K a 0 (α^2-a*t^2) →ₐ[K] Matrix (Fin 2) (Fin 2) K :=
    { toFun := F
      map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [F]
      map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [F, Matrix.one_apply]
      map_add' := fun x y => by
        rcases x with ⟨x₀,x₁,x₂,x₃⟩
        rcases y with ⟨y₀,y₁,y₂,y₃⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [F, QuaternionAlgebra.mk_add_mk] <;> ring
      map_mul' := by
        rintro ⟨x₀,x₁,x₂,x₃⟩ ⟨y₀,y₁,y₂,y₃⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [F, Matrix.mul_apply, Fin.sum_univ_two, QuaternionAlgebra.mk_mul_mk] <;> ring
      commutes' := fun x => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [F, QuaternionAlgebra.algebraMap_eq, Matrix.algebraMap_matrix_apply] }
  have hi : Function.Injective f := by
    intro x y hxy
    have he (i j : Fin 2) : F x i j = F y i j := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) hxy
    have h00 := he 0 0
    have h01 := he 0 1
    have h10 := he 1 0
    have h11 := he 1 1
    simp [F] at h00 h01 h10 h11
    have hj : x.imJ = y.imJ := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 ha) hb)
      linear_combination a*α*(h00-h11) - a^2*t*h10 + a*t*h01
    have hk : x.imK = y.imK := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 ha) hb)
      linear_combination -a*t*(h00-h11) + a*α*h10 - α*h01
    have hr : x.re = y.re := by
      apply mul_left_cancel₀ h2
      linear_combination h00+h11
    have hii : x.imI = y.imI := by
      simpa [hj, hk] using h10
    exact QuaternionAlgebra.ext hr hii hj hk
  have hdim : Module.finrank K (QuaternionAlgebra K a 0 (α^2-a*t^2)) = Module.finrank K (Matrix (Fin 2) (Fin 2) K) := by
    simp [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
  exact ⟨AlgEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := f.toLinearMap)).mp hi⟩⟩
