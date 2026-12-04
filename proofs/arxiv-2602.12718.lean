import OMAStatements.S_arxiv_2602_12718

namespace OMA.X_arxiv_2602_12718

open scoped TensorProduct

noncomputable def ev (R D : Type*) [CommRing R] (g : D) : MonoidAlgebra R D →ₗ[R] R :=
  Finsupp.lapply g ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem ev_apply (R D : Type*) [CommRing R] (g : D) (y : MonoidAlgebra R D) :
    ev R D g y = y.coeff g := rfl

noncomputable def Psi (R D : Type*) [CommRing R] (g : D) :
    MonoidAlgebra R D ⊗[R] MonoidAlgebra R D →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (ev R D g) (ev R D g))

theorem Psi_tmul (R D : Type*) [CommRing R] (g : D) (a b : MonoidAlgebra R D) :
    Psi R D g (a ⊗ₜ b) = a.coeff g * b.coeff g := rfl

theorem Psi_comul (R D : Type*) [CommRing R] [CommGroup D] (g : D) (y : MonoidAlgebra R D) :
    Psi R D g (Coalgebra.comul (R := R) y) = y.coeff g := by
  classical
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single m r =>
    rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul, Psi_tmul]
    simp only [MonoidAlgebra.lsingle_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp

theorem primitive_zero (R D : Type*) [CommRing R] [CommGroup D] (y : MonoidAlgebra R D)
    (hy : Coalgebra.comul (R := R) y = y ⊗ₜ 1 + 1 ⊗ₜ y) : y = 0 := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext g
  have h := Psi_comul R D g y
  rw [hy, map_add, Psi_tmul, Psi_tmul, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.single_apply] at h
  simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs at h with hg
  · linear_combination h
  · simpa using h.symm

end OMA.X_arxiv_2602_12718

open OMA.X_arxiv_2602_12718 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_12718.main := by
  intro k R D V _ _ _ _ _ _ _ _ f
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro m
  have h1 := CoalgHomClass.map_comp_comul_apply f (SymmetricAlgebra.ι R _ m)
  rw [SymmetricAlgebra.comul_ι, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul] at h1
  have h0 : f (SymmetricAlgebra.ι R _ m) = 0 := by
    apply primitive_zero
    simpa using h1.symm
  change f (SymmetricAlgebra.ι R _ m) = (Algebra.ofId R (MonoidAlgebra R D))
    (SymmetricAlgebra.algebraMapInv (SymmetricAlgebra.ι R _ m))
  rw [SymmetricAlgebra.algebraMapInv_ι, map_zero]
  exact h0
