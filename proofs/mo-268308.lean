import OMAStatements.S_mo_268308
import Mathlib

/-!
By induction on the path, the transport of the rebased representation along a path from i to j
is (g j) * transport * (g i)⁻¹. For a closed path this is a conjugate of the original transport,
so the characteristic polynomials agree, hence so do the spectral polynomials.
-/

theorem OMA.solution : type_of% @OMA.S_mo_268308.main := by
  intro V _ d A g v p _ _
  have key : ∀ {i j : V} (q : Quiver.Path i j),
      OMA.S_mo_268308.transport d (OMA.S_mo_268308.rebase d A g) q
        = (g j).val * OMA.S_mo_268308.transport d A q * (g i)⁻¹.val := by
    intro i j q
    induction q with
    | nil =>
      simp only [OMA.S_mo_268308.transport]
      rw [Matrix.mul_one, Units.mul_inv]
    | cons q e ih =>
      simp only [OMA.S_mo_268308.transport]
      rw [ih]
      simp only [OMA.S_mo_268308.rebase, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (g _)⁻¹.val, Units.inv_mul, Matrix.one_mul]
  rw [key, Matrix.coe_units_inv]
  unfold OMA.S_mo_268308.spectral
  rw [Matrix.charpoly_units_conj]
