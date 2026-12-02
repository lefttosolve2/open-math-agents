import OMAStatements.S_mo_471778

theorem OMA.solution : type_of% @OMA.S_mo_471778.main := by
  intro F _ a b p r h2 ha hb hpr
  let q : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) F) a 0 b :=
    { i := !![0, a; 1, 0]
      j := !![p, -(a * r); r, -p]
      k := !![a * r, -(a * p); p, -(a * r)]
      i_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_j := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, ← hpr] <;> ring
      i_mul_j := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      j_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
  have hinj : Function.Injective q.liftHom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e00 := congrFun (congrFun hx 0) 0
    have e01 := congrFun (congrFun hx 0) 1
    have e10 := congrFun (congrFun hx 1) 0
    have e11 := congrFun (congrFun hx 1) 1
    simp [q, QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift,
      Matrix.algebraMap_matrix_apply] at e00 e01 e10 e11
    have h1 : x.re = 0 := by
      have : (2 : F) * x.re = 0 := by linear_combination e00 + e11
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2
      · exact h
    have h3 : p * x.imJ + a * r * x.imK = 0 := by linear_combination e00 - h1
    have h4 : x.imI - r * x.imJ - p * x.imK = 0 := by
      have : a * (x.imI - r * x.imJ - p * x.imK) = 0 := by linear_combination e01
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h ha
      · exact h
    have h5 : x.imI = 0 := by
      have : (2 : F) * x.imI = 0 := by linear_combination e10 + h4
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2
      · exact h
    have h6 : r * x.imJ + p * x.imK = 0 := by linear_combination e10 - h5
    have h7 : x.imJ = 0 := by
      have : b * x.imJ = 0 := by linear_combination p * h3 - a * r * h6 - x.imJ * hpr
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hb
      · exact h
    have h8 : x.imK = 0 := by
      have : b * x.imK = 0 := by linear_combination p * h6 - r * h3 - x.imK * hpr
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hb
      · exact h
    ext <;> simp [h1, h5, h7, h8]
  have hsurj : Function.Surjective q.liftHom := by
    have hr : Module.finrank F (QuaternionAlgebra F a 0 b) =
        Module.finrank F (Matrix (Fin 2) (Fin 2) F) := by
      simp [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
      (f := q.liftHom.toLinearMap)).mp hinj
  refine ⟨AlgEquiv.ofBijective q.liftHom ⟨hinj, hsurj⟩, ?_, ?_⟩
  · simp [q, QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift]
  · simp [q, QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift]
