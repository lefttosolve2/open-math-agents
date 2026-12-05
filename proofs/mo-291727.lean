import OMAStatements.S_mo_291727
import Mathlib
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_291727.main := by
  intro P L Z R h1 h2 hz hR he hr
  dsimp only
  have hi : HasProd (fun p => (L p 2)⁻¹) (Z 2)⁻¹ := he.inv₀ hz
  have hc := hi.congr_fun (g := fun p => (L p 1)⁻¹ * (L p 1 / L p 2)) (by
    intro p
    field_simp [h1 p, h2 p])
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [hc.tprod_eq, div_eq_mul_inv]
  · rw [hc.tprod_eq, ← div_eq_mul_inv]
    exact (hr.div_const (Z 2)).congr' (Filter.Eventually.of_forall (fun s => mul_div_assoc _ _ _))
  · intro p
    have hp : (L p 1)⁻¹ * (L p 1 / L p 2) = 1 / L p 2 := by field_simp [h1 p, h2 p]
    rw [hp, div_left_inj' (h2 p), eq_comm]
