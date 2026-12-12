import OMAStatements.S_mo_268308
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_268308.Pf

open OMA.S_mo_268308

theorem transport_rebase {V : Type} [Quiver V] (d : V → ℕ) (A : Rep d)
    (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) {u v : V} (p : Quiver.Path u v) :
    transport d (rebase d A g) p = (g v).val * transport d A p * (g u)⁻¹.val := by
  induction p with
  | nil => simp [transport]
  | cons p e ih =>
    rename_i j k
    simp only [transport, ih, rebase]
    have h1 : (g j)⁻¹.val * (g j).val = 1 := by simp
    calc (g k).val * A e * (g j)⁻¹.val * ((g j).val * transport d A p * (g u)⁻¹.val)
        = (g k).val * A e * ((g j)⁻¹.val * (g j).val) * transport d A p * (g u)⁻¹.val := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem main' {V : Type} [Quiver V] (d : V → ℕ) : ∀ (A : Rep d) (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ)
    (v : V) (p : Quiver.Path v v), 0 < p.length → 0 < d v →
    spectral (transport d (rebase d A g) p) = spectral (transport d A p) := by
  intro A g v p _ _
  rw [transport_rebase]
  have : ((g v)⁻¹).val = (g v).val⁻¹ := by simp
  unfold spectral
  rw [this, Matrix.charpoly_units_conj]

end OMA.S_mo_268308.Pf

theorem OMA.solution : type_of% @OMA.S_mo_268308.main := @OMA.S_mo_268308.Pf.main'
