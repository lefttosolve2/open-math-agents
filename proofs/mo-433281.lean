import OMAStatements.S_mo_433281
open scoped Cardinal
namespace OMA.P_mo_433281
private noncomputable def regularDual (A : Type) [Ring A] [Algebra ℚ A] :
    (A →ₗ[A] A) ≃ₗ[ℚ] A where
  toFun f := f 1
  invFun a := LinearMap.toSpanSingleton A A a
  left_inv f := by
    apply LinearMap.ext
    intro x
    change x • f 1 = f x
    rw [← f.map_smul]
    simp
  right_inv a := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exterior_rank :
    Cardinal.aleph0 ≤ Module.rank ℚ
      (CliffordAlgebra (0 : QuadraticForm ℚ (ℕ →₀ ℚ))) := by
  let b : Module.Basis (Finset ℕ) ℚ
      (CliffordAlgebra (0 : QuadraticForm ℚ (ℕ →₀ ℚ))) :=
    (Finsupp.basisSingleOne.ExteriorAlgebra :
      Module.Basis (Finset ℕ) ℚ (ExteriorAlgebra ℚ (ℕ →₀ ℚ)))
  have rank_eq : #(Finset ℕ) = Module.rank ℚ
      (CliffordAlgebra (0 : QuadraticForm ℚ (ℕ →₀ ℚ))) := by
    simpa only [Cardinal.lift_id] using b.mk_eq_rank
  exact rank_eq ▸ Cardinal.aleph0_le_mk (Finset ℕ)
end OMA.P_mo_433281

/-- The unrestricted isomorphism fails on the regular module of the exterior algebra
of a countably infinite-dimensional rational vector space. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433281.main) := by
  intro h
  let V := ℕ →₀ ℚ
  let Q : QuadraticForm ℚ V := 0
  let A := CliffordAlgebra Q
  obtain ⟨e, -⟩ := h ℚ V Q A
  have eq := (e.trans (OMA.P_mo_433281.regularDual A)).rank_eq
  have lt := rank_lt_rank_dual OMA.P_mo_433281.exterior_rank
  exact lt.ne eq.symm
