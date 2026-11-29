import OMAStatements.S_mo_109569

open Matrix Polynomial
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_109569.main := by
  intro n A x
  let A' := (Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix A
  let M : Matrix (Fin n) (Fin n) (Polynomial ℝ) := (Polynomial.X : Polynomial ℝ) • 1 + A'
  let x' := fun i => Polynomial.C (x i)
  refine ⟨x' ⬝ᵥ ((M.adjugate * A') *ᵥ x'), M.det, ?_, ?_⟩
  · have hm : M = (-A).charmatrix := by
      ext i j
      by_cases hij : i = j <;>
        simp [M, A', Matrix.charmatrix, Matrix.scalar_apply, RingHom.mapMatrix_apply, hij]
    rw [hm, ← Matrix.charpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · intro k Aₖ hk
    let f := Polynomial.evalRingHom k
    have hA : f.mapMatrix A' = A := by ext; simp [f, A', RingHom.mapMatrix_apply]
    have hM : f.mapMatrix M = Aₖ := by
      ext i j
      by_cases hij : i = j <;>
        simp [f, M, A', Aₖ, RingHom.mapMatrix_apply, hij, add_comm]
    have hD : (M.det).eval k = Aₖ.det := by
      change f M.det = _
      rw [f.map_det, hM]
    have hN : (x' ⬝ᵥ ((M.adjugate * A') *ᵥ x')).eval k =
        x ⬝ᵥ ((Aₖ.adjugate * A) *ᵥ x) := by
      change f (x' ⬝ᵥ ((M.adjugate * A') *ᵥ x')) = _
      have he (T : Matrix (Fin n) (Fin n) (Polynomial ℝ)) :
          (f ∘ (T *ᵥ x')) = (f.mapMatrix T) *ᵥ (f ∘ x') := by
        funext i
        exact RingHom.map_mulVec f T x' i
      rw [RingHom.map_dotProduct, he, map_mul, f.map_adjugate, hM, hA]
      simp [f, x', Function.comp_def]
    refine ⟨hD, ?_⟩
    rw [hD, hN, Matrix.inv_def, smul_mul_assoc, Matrix.smul_mulVec, dotProduct_smul]
    simp [div_eq_mul_inv, mul_comm]
