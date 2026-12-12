import OMAReductions.R_mo_108852_R1

-- Step mo-108852.R1.H1: hypothesis H1 of reduction mo-108852.R1
-- Credit: @para1lel
-- H1 := ∀ (R : Type) [CommRing R] (n k : ℕ) (A B : Matrix (Fin n) (Fin n) R)     (P : (Matrix (Fin n) (Fin n) R)ˣ),     A * P.val = P.val * B →     ∃ U : (Matrix (Subsets n k) (Subsets n k) R)ˣ,       additiveCompound k A * U.val = U.val * additiveCompound k B

open Matrix Polynomial OMA.S_mo_108852

namespace CompoundUnits

variable {R : Type} [CommRing R]
noncomputable section

-- The exterior-power matrix formula and pencil argument are adapted from @evnsnclr.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L23-L24 (via LTS Wiki)
private def idx {n k : ℕ} (S : Subsets n k) : Fin k ↪o Fin n :=
  S.val.orderEmbOfFin S.property

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L26-L28 (via LTS Wiki)
private def compound {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Subsets n k) (Subsets n k) R :=
  fun S T => (A.submatrix (idx S) (idx T)).det

-- In the exterior-power basis, each matrix entry is a minor determinant.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L31-L54 (via LTS Wiki)
private theorem matrix_formula {n k : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    LinearMap.toMatrix ((Pi.basisFun R (Fin n)).exteriorPower k)
      ((Pi.basisFun R (Fin n)).exteriorPower k)
      (exteriorPower.map k (Matrix.toLin' M)) = compound k M := by
  classical
  ext S T
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [idx, Set.powersetCard.ofFinEmbEquiv_symm_apply, Matrix.toLin'_apply]

-- The exterior power takes the identity to the identity. Thus the compound
-- of the inverse is an inverse for the compound of any invertible matrix.
private def compoundHom (R : Type) [CommRing R] (n k : ℕ) :
    Matrix (Fin n) (Fin n) R →* Matrix (Subsets n k) (Subsets n k) R := by
  let b : Module.Basis (Subsets n k) R _ := (Pi.basisFun R (Fin n)).exteriorPower k
  have hm (M : Matrix (Fin n) (Fin n) R) :
      LinearMap.toMatrix b b (exteriorPower.map k (Matrix.toLin' M)) = compound k M :=
    matrix_formula M
  refine ⟨⟨compound k, ?_⟩, ?_⟩
  · rw [← hm, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]
  · intro A B
    change compound k (A * B) = compound k A * compound k B
    rw [← hm, ← hm, ← hm, Matrix.toLin'_mul, exteriorPower.map_comp,
      LinearMap.toMatrix_comp b b b]

private theorem compound_mul {n k : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    compound k (A * B) = compound k A * compound k B :=
  map_mul (compoundHom R n k) A B

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L56-L58 (via LTS Wiki)
private def pencil {ι : Type} [DecidableEq ι] (A : Matrix ι ι R) :
    Matrix ι ι (Polynomial R) :=
  fun i j => (if i = j then 1 else 0) + X * C (A i j)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L60-L61 (via LTS Wiki)
private theorem compound_pencil {n k : ℕ} (A : Matrix (Fin n) (Fin n) R) (S T : Subsets n k) :
    ((compound k (pencil A)) S T).coeff 1 = additiveCompound k A S T := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L63-L74 (via LTS Wiki)
private theorem pencil_intertwine {ι : Type} [Fintype ι] [DecidableEq ι] (A P T : Matrix ι ι R)
    (h : A * P = P * T) :
    pencil A * P.map (C : R →+* Polynomial R) = P.map (C : R →+* Polynomial R) * pencil T := by
  classical
  have hp (M : Matrix ι ι R) :
      pencil M = 1 + (X : Polynomial R) • (M.map (C : R →+* Polynomial R)) := by
    ext i j
    simp [pencil, Matrix.one_apply, smul_eq_mul]
  rw [hp, hp, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have hh := congrArg (fun Q : Matrix ι ι R => Q.map (C : R →+* Polynomial R)) h
  simp only [Matrix.map_mul] at hh
  rw [hh]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L76-L80 (via LTS Wiki)
private theorem compound_map {n k : ℕ} (P : Matrix (Fin n) (Fin n) R) :
    compound k (P.map (C : R →+* Polynomial R)) = (compound k P).map C := by
  apply Matrix.ext
  intro S T
  exact ((C : R →+* Polynomial R).map_det (P.submatrix (idx S) (idx T))).symm

-- The constant factor in each product lets coefficient 1 pass through matrix multiplication.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-108852.lean#L83-L92 (via LTS Wiki)
private theorem additive_intertwine {n k : ℕ} (A P T : Matrix (Fin n) (Fin n) R)
    (h : A * P = P * T) :
    additiveCompound k A * compound k P = compound k P * additiveCompound k T := by
  have hm := congrArg (compound (R := Polynomial R) (n := n) k) (pencil_intertwine A P T h)
  rw [compound_mul, compound_mul, compound_map] at hm
  ext S U
  have hh := congrArg (fun M : Matrix (Subsets n k) (Subsets n k) (Polynomial R) =>
    (M S U).coeff 1) hm
  simpa only [Matrix.mul_apply, finsetSum_coeff, Matrix.map_apply, coeff_mul_C, coeff_C_mul,
    compound_pencil] using hh

end
end CompoundUnits

open CompoundUnits in
theorem OMA.solution : OMA.R_mo_108852_R1.H1 := by
  intro R _ n k A B P h
  exact ⟨Units.map (compoundHom R n k) P, additive_intertwine (k := k) A P.val B h⟩

