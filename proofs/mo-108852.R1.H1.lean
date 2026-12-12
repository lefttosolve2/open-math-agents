import OMAReductions.R_mo_108852_R1

/-!
# Proof of `mo-108852.R1.H1`

An invertible intertwiner `P` (`A * P = P * B`) induces an invertible intertwiner
`U = compound k P` on additive compounds (`additiveCompound k A * U = U * additiveCompound k B`).

Adapted from the exterior-power compound development in `proofs/mo-108852.lean`, adding
`compound_one` to equip `compound k P.val` with its inverse `compound k P.inv`.
-/

open scoped BigOperators
open Matrix Polynomial
open OMA.S_mo_108852

namespace OMA.Mo108852H1

variable {R : Type} [CommRing R]

noncomputable section

def idx {n k : ℕ} (S : Subsets n k) : Fin k ↪o Fin n :=
  S.val.orderEmbOfFin S.property

def compound {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Subsets n k) (Subsets n k) R :=
  fun S T => (A.submatrix (idx S) (idx T)).det

theorem compound_mul {n k : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    compound k (A * B) = compound k A * compound k B := by
  classical
  let b := Pi.basisFun R (Fin n)
  let b' : Module.Basis (Subsets n k) R _ := b.exteriorPower k
  have hm (M : Matrix (Fin n) (Fin n) R) :
      LinearMap.toMatrix (b.exteriorPower k) (b.exteriorPower k)
        (exteriorPower.map k (Matrix.toLin' M)) = compound k M := by
    ext S T
    rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
      exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp [b, compound, idx, Set.powersetCard.ofFinEmbEquiv_symm_apply,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hm' (M : Matrix (Fin n) (Fin n) R) :
      LinearMap.toMatrix b' b' (exteriorPower.map k (Matrix.toLin' M)) = compound k M :=
    hm M
  have hc : LinearMap.toMatrix b' b' (exteriorPower.map k (Matrix.toLin' (A * B))) =
      LinearMap.toMatrix b' b' (exteriorPower.map k (Matrix.toLin' A)) *
        LinearMap.toMatrix b' b' (exteriorPower.map k (Matrix.toLin' B)) := by
    rw [Matrix.toLin'_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp b' b' b']
  exact (hm' (A * B)).symm.trans (hc.trans (congrArg₂ (· * ·) (hm' A) (hm' B)))

theorem compound_one {n k : ℕ} :
    compound (R := R) (n := n) k 1 = 1 := by
  ext S T
  by_cases hST : S = T
  · subst hST
    rw [Matrix.one_apply_eq]
    have hsub : (1 : Matrix (Fin n) (Fin n) R).submatrix (idx S) (idx S) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.submatrix_apply]
      · have hne : idx S i ≠ idx S j := fun h => hij ((idx S).injective h)
        rw [Matrix.submatrix_apply, Matrix.one_apply_ne hne, Matrix.one_apply_ne hij]
    rw [compound, hsub, Matrix.det_one]
  · rw [Matrix.one_apply_ne hST, compound, Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    suffices hp : (∏ i : Fin k, (1 : Matrix (Fin n) (Fin n) R) (idx S (σ i)) (idx T i)) = 0 by
      simpa only [Matrix.submatrix_apply, hp, smul_zero]
    by_contra hp
    have heq (i : Fin k) : idx S (σ i) = idx T i := by
      by_contra hne
      exact hp (Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hne))
    have eqs : (idx S : Fin k → Fin n) ∘ σ = idx T := funext heq
    apply hST
    apply Subtype.ext
    apply Finset.coe_injective
    simpa only [idx, Finset.range_orderEmbOfFin] using
      (σ.surjective.range_comp (idx S)).symm.trans (congrArg Set.range eqs)

def pencil {ι : Type} [DecidableEq ι] (A : Matrix ι ι R) :
    Matrix ι ι (Polynomial R) :=
  fun i j => (if i = j then 1 else 0) + X * C (A i j)

theorem compound_pencil {n k : ℕ} (A : Matrix (Fin n) (Fin n) R) (S T : Subsets n k) :
    ((compound k (pencil A)) S T).coeff 1 = additiveCompound k A S T := rfl

theorem pencil_intertwine {ι : Type} [Fintype ι] [DecidableEq ι] (A P T : Matrix ι ι R)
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

theorem compound_map {n k : ℕ} (P : Matrix (Fin n) (Fin n) R) :
    compound k (P.map (C : R →+* Polynomial R)) = (compound k P).map C := by
  apply Matrix.ext
  intro S T
  exact ((C : R →+* Polynomial R).map_det (P.submatrix (idx S) (idx T))).symm

theorem additive_intertwine {n k : ℕ} (A P T : Matrix (Fin n) (Fin n) R)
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

end OMA.Mo108852H1

theorem OMA.solution : OMA.R_mo_108852_R1.H1 := by
  intro R _ n k A B P h
  let U : (Matrix (Subsets n k) (Subsets n k) R)ˣ :=
    { val := OMA.Mo108852H1.compound k P.val
      inv := OMA.Mo108852H1.compound k P.inv
      val_inv := by
        rw [← OMA.Mo108852H1.compound_mul, P.val_inv, OMA.Mo108852H1.compound_one]
      inv_val := by
        rw [← OMA.Mo108852H1.compound_mul, P.inv_val, OMA.Mo108852H1.compound_one] }
  exact ⟨U, OMA.Mo108852H1.additive_intertwine A P.val B h⟩
