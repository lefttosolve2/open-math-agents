import OMAStatements.S_mo_76525

namespace OMA.X_mo_76525

variable {K G : Type*} [Field K] [Group G] [Fintype G] [DecidableEq G]

noncomputable def regular : MonoidAlgebra K G →ₐ[K] Matrix G G K :=
  (LinearMap.toMatrixAlgEquiv (MonoidAlgebra.basis G K)).toAlgHom.comp
    (Algebra.lmul K (MonoidAlgebra K G))

lemma regular_eq (a : MonoidAlgebra K G) :
    regular a = Matrix.of (fun g h => a.coeff (g * h⁻¹)) := by
  apply Matrix.ext
  intro g h
  change LinearMap.toMatrixAlgEquiv (MonoidAlgebra.basis G K)
    (Algebra.lmul K (MonoidAlgebra K G) a) g h = _
  rw [LinearMap.toMatrixAlgEquiv_apply, MonoidAlgebra.basis_apply]
  change (a * MonoidAlgebra.single h 1).coeff g = a.coeff (g * h⁻¹)
  simp

lemma unit_iff_det (a : MonoidAlgebra K G) : IsUnit a ↔ (regular a).det ≠ 0 := by
  rw [← Algebra.lmul_isUnit_iff (R := K)]
  rw [← isUnit_map_iff (LinearMap.toMatrixAlgEquiv (MonoidAlgebra.basis G K))]
  change IsUnit (regular a) ↔ (regular a).det ≠ 0
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

end OMA.X_mo_76525

open OMA.X_mo_76525 in
theorem OMA.solution : type_of% @OMA.S_mo_76525.main := by
  intro p hp G hgroup hfinite hdec x
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  constructor
  · intro h y
    obtain ⟨z, hz⟩ := h y
    have hmul : z * (y * x + 1) = 1 := by
      rw [Submodule.mem_bot, sub_eq_zero] at hz
      simpa [mul_add, mul_assoc] using hz
    rw [← regular_eq]
    apply Matrix.det_ne_zero_of_left_inverse (B := regular z)
    rw [← map_mul, hmul, map_one]
  · intro h y
    have hu : IsUnit (y * x + 1) := (unit_iff_det _).mpr (by simpa only [regular_eq] using h y)
    obtain ⟨z, hz⟩ := hu.exists_left_inv
    refine ⟨z, ?_⟩
    rw [Submodule.mem_bot, sub_eq_zero]
    simpa [mul_add, mul_assoc] using hz
