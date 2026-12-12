import OMAStatements.S_mo_217986

open OMA.S_mo_217986
open Matrix hiding vec
open Function Finset

theorem OMA.solution : type_of% @OMA.S_mo_217986.main := by
  intro n m d A Q B K R E t x J F W L h
  have eqn (P : M n) : Fᵀ * P + P * F + W = 0 ↔ L *ᵥ vec P = vec (-W) := by
    simp [← eq_neg_iff_add_eq_zero, ← Matrix.ext_iff, funext_iff, Prod.forall, L, mulVec, dotProduct,
      coeff, vec, Fintype.sum_prod_type, add_mul, sum_add_distrib, ite_mul,
      sum_ite_irrel, mul_apply]
    simp [mul_comm]
  have u : IsUnit L := by simpa [isUnit_iff_isUnit_det] using h
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.mpr u (vec (-W))
  simp_rw [eqn, ← hv, (mulVec_injective_of_isUnit u).eq_iff]
  trans cost x v = J
  · exact ⟨fun ⟨_, e, hj⟩ => e ▸ hj, fun hj => ⟨curry v, rfl, hj⟩⟩
  rw [← mul_right_inj' h]
  simp [mulVec_mulVec, adjugate_mul, smul_mulVec, cost, mul_sum, mul_left_comm, mul_assoc]
