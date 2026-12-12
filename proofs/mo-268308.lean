import OMAStatements.S_mo_268308

open OMA.S_mo_268308

namespace OMA.P_mo_268308

theorem transport_rebase {V : Type} [Quiver V] (d : V → ℕ) (A : Rep d)
    (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) {i j : V} (p : Quiver.Path i j) :
    transport d (rebase d A g) p = (g j).val * transport d A p * (g i)⁻¹.val := by
  induction p with
  | nil => simp [transport]
  | @cons k l p e ih =>
    simp only [transport, rebase, ih]
    have h : (g k)⁻¹.val * (g k).val = 1 := Units.inv_mul (g k)
    calc (g l).val * A e * (g k)⁻¹.val * ((g k).val * transport d A p * (g i)⁻¹.val)
        = (g l).val * A e * ((g k)⁻¹.val * (g k).val) * transport d A p * (g i)⁻¹.val := by
          simp only [Matrix.mul_assoc]
      _ = (g l).val * (A e * transport d A p) * (g i)⁻¹.val := by
          rw [h]; simp only [Matrix.mul_one, Matrix.mul_assoc]

end OMA.P_mo_268308

theorem OMA.solution : type_of% @OMA.S_mo_268308.main := by
  intro V _ d A g v p _ _
  rw [OMA.P_mo_268308.transport_rebase]
  have h : ((g v).val * transport d A p * (g v)⁻¹.val).charpoly = (transport d A p).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  unfold spectral
  rw [h]
