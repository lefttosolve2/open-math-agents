import OMAStatements.S_mo_435993

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_435993.main := by
  intro p _ hp a b c B M
  have ht : (2 : AdjoinRoot p) = 0 := by
    have h : (2 : ZMod 2) = 0 := by decide
    calc
      (2 : AdjoinRoot p) = algebraMap (ZMod 2) (AdjoinRoot p) 2 := (map_ofNat _ 2).symm
      _ = 0 := by rw [h, map_zero]
  let L : AdjoinRoot p →ₗ[ZMod 2] AdjoinRoot p :=
    { toFun := fun x => a * x^2 + b*x
      map_add' := by
        intro x y
        simp only [add_sq, ht, zero_mul, add_zero]
        ring
      map_smul' := by
        intro r x
        have hr : r = 0 ∨ r = 1 := by revert r; decide
        rcases hr with rfl | rfl <;> simp }
  have hM : LinearMap.toMatrix B B L = M := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (AdjoinRoot.modByMonicHom hp (L (B j))).coeff i = _
    have hB : B j = AdjoinRoot.root p ^ (j : ℕ) := (AdjoinRoot.powerBasis' hp).basis_eq_pow j
    rw [hB]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ← pow_mul, mul_comm (j : ℕ) 2, M]
  intro x
  rw [← hM]
  change L x = c ↔ (LinearMap.toMatrix B B L).mulVec (B.repr x) = B.repr c
  rw [LinearMap.toMatrix_mulVec_repr B B L x]
  exact ⟨fun h => by rw [h], fun h => B.repr.injective (Finsupp.ext fun j => congrFun h j)⟩
