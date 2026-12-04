import OMAStatements.S_mo_471778

open scoped Quaternion
open QuaternionAlgebra Matrix

theorem OMA.solution : type_of% @OMA.S_mo_471778.main := by
  intro F _ a b h2 ha hb
  have build (x y : F) (hxy : x^2 - a * y^2 = b) :
      ∃ e : ℍ[F,a,b] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F,
        e (Basis.self F).i = !![0, a; 1, 0] ∧
        e (Basis.self F).j = !![x, -a*y; y, -x] := by
    let A : Matrix (Fin 2) (Fin 2) F := !![0, a; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) F := !![x, -a*y; y, -x]
    let D : Basis (Matrix (Fin 2) (Fin 2) F) a 0 b :=
      { i := A
        j := B
        k := A * B
        i_mul_i := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
        j_mul_j := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;>
            first | linear_combination hxy | ring
        i_mul_j := rfl
        j_mul_i := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
    let f := D.liftHom
    have hinj : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).mpr
      intro q hq
      have entries (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M i j) hq
      have e00 := entries 0 0
      have e01 := entries 0 1
      have e10 := entries 1 0
      have e11 := entries 1 1
      simp [f, Basis.lift, D, A, B, Matrix.mul_apply, Fin.sum_univ_two,
        Algebra.algebraMap_eq_smul_one] at e00 e01 e10 e11
      have hqr : q.re = 0 := (mul_eq_zero.mp (show 2 * q.re = 0 by
        linear_combination e00 + e11)).resolve_left h2
      have hqi : q.imI = 0 := (mul_eq_zero.mp (show (2*a) * q.imI = 0 by
        linear_combination e01 + a * e10)).resolve_left (mul_ne_zero h2 ha)
      have hqj : q.imJ = 0 := (mul_eq_zero.mp (show b * q.imJ = 0 by
        linear_combination x * e00 - a*y * e10 - x * hqr + a*y*hqi - q.imJ*hxy)).resolve_left hb
      have hqk : q.imK = 0 := (mul_eq_zero.mp (show b * q.imK = 0 by
        linear_combination x * e10 - y*e00 + y*hqr - x*hqi - q.imK*hxy)).resolve_left hb
      ext <;> simp [hqr, hqi, hqj, hqk]
    have hdim : Module.finrank F ℍ[F,a,b] = Module.finrank F (Matrix (Fin 2) (Fin 2) F) := by
      simp [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
    have hsurj : Function.Surjective f := by
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := f.toLinearMap)).mp hinj
    refine ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩, ?_, ?_⟩
    · simp [f, Basis.lift, D, A]
    · simp [f, Basis.lift, D, B]
  refine ⟨⟨?_, ?_⟩, build⟩
  · rintro ⟨e⟩
    by_cases hsquare : ∃ s : F, s^2 = a
    · obtain ⟨s, hs⟩ := hsquare
      have hs0 : s ≠ 0 := by
        intro h
        apply ha
        simp [← hs, h]
      refine ⟨(b+1)/2, (1-b)/(2*s), ?_⟩
      rw [← hs]
      field_simp
      ring
    · let Q := (Basis.self F : Basis ℍ[F,a,b] a 0 b).compHom e.toAlgHom
      let A := Q.i
      let B := Q.j
      have hA : A * A = a • (1 : Matrix (Fin 2) (Fin 2) F) := by simpa [A] using Q.i_mul_i
      have hB : B * B = b • (1 : Matrix (Fin 2) (Fin 2) F) := Q.j_mul_j
      have hAB : B * A = -(A * B) := by
        rw [show A * B = Q.k from Q.i_mul_j]
        simpa [A, B] using Q.j_mul_i
      have hA00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) hA
      have hAB00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) hAB
      have hB00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) hB
      simp [Matrix.mul_apply, Fin.sum_univ_two] at hA00 hAB00 hB00
      have h10 : A 1 0 ≠ 0 := by
        intro hz
        apply hsquare
        exact ⟨A 0 0, by simpa [hz, pow_two] using hA00⟩
      refine ⟨B 0 0 - B 1 0 / A 1 0 * A 0 0, B 1 0 / A 1 0, ?_⟩
      field_simp
      linear_combination
        (B 1 0)^2 * hA00 - B 1 0 * A 1 0 * hAB00 + (A 1 0)^2 * hB00
  · rintro ⟨x, y, hxy⟩
    obtain ⟨e, _, _⟩ := build x y hxy
    exact ⟨e⟩
