import OMAStatements.S_arxiv_2602_12718

open scoped TensorProduct

namespace OMA.Arxiv260212718

open MonoidAlgebra

variable {R D : Type*} [CommRing R]

lemma tensor_coeff (a b : MonoidAlgebra R D) (d e : D) :
    (MonoidAlgebra.tensorEquiv R (a ⊗ₜ[R] b)).coeff (d, e) = a.coeff d * b.coeff e := by
  simp [MonoidAlgebra.tensorEquiv, finsuppTensorFinsupp'_apply_apply]

lemma comul_diagonal_coeff (u : MonoidAlgebra R D) (d : D) :
    (MonoidAlgebra.tensorEquiv R (Coalgebra.comul u)).coeff (d, d) = u.coeff d := by
  classical
  let evalD : MonoidAlgebra R D →ₗ[R] R :=
    (Finsupp.lapply d).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  let evalDD : MonoidAlgebra R (D × D) →ₗ[R] R :=
    (Finsupp.lapply (d, d)).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  have h : evalDD.comp ((MonoidAlgebra.tensorEquiv R).toLinearMap.comp Coalgebra.comul) = evalD := by
    apply MonoidAlgebra.lhom_ext'
    intro e
    apply LinearMap.ext
    intro r
    change (MonoidAlgebra.tensorEquiv R (Coalgebra.comul (single e r))).coeff (d, d) =
      (single e r).coeff d
    by_cases he : e = d
    · subst e
      simp [CommSemiring.comul_apply]
    · simp [CommSemiring.comul_apply, he]
  exact LinearMap.congr_fun h u

lemma primitive_eq_zero [Monoid D] (u : MonoidAlgebra R D)
    (h : Coalgebra.comul u = u ⊗ₜ[R] 1 + 1 ⊗ₜ[R] u) : u = 0 := by
  classical
  ext d
  have hCoeff := congrArg
    (fun t => (MonoidAlgebra.tensorEquiv R t).coeff (d, d)) h
  simp only [comul_diagonal_coeff, map_add, coeff_add, Finsupp.add_apply, tensor_coeff] at hCoeff
  change u.coeff d = 0
  by_cases hd : d = 1
  · subst d
    rw [coeff_one_one, mul_one, one_mul] at hCoeff
    exact add_left_cancel (show u.coeff 1 + u.coeff 1 = u.coeff 1 + 0 by
      simpa only [add_zero] using hCoeff.symm)
  · have hOne : (1 : MonoidAlgebra R D).coeff d = 0 := by
      simp [MonoidAlgebra.one_def, Ne.symm hd]
    simpa [hOne] using hCoeff

end OMA.Arxiv260212718

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_12718.main := by
  intro k R D V _ _ _ _ _ _ _ _ f
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro x
  change f (SymmetricAlgebra.ι R (R ⊗[k] V) x) =
    ((Algebra.ofId R (MonoidAlgebra R D)).comp SymmetricAlgebra.algebraMapInv)
      (SymmetricAlgebra.ι R (R ⊗[k] V) x)
  rw [AlgHom.comp_apply, SymmetricAlgebra.algebraMapInv_ι, map_zero]
  apply OMA.Arxiv260212718.primitive_eq_zero
  simpa only [SymmetricAlgebra.comul_ι, map_add, TensorProduct.map_tmul,
    BialgHom.coe_toLinearMap, map_one] using
    (CoalgHomClass.map_comp_comul_apply f (SymmetricAlgebra.ι R (R ⊗[k] V) x)).symm
