import OMAStatements.S_arxiv_2209_06757
import Mathlib

open scoped Matrix Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06757.main := by
  intro n A₀ Aτ τ _ root hroot
  obtain ⟨v, hv0, hv⟩ := hroot
  set M := OMA.S_arxiv_2209_06757.characteristicMatrix A₀ Aτ τ root with hM
  set x : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm v with hx
  have key := Matrix.l2_opNorm_mulVec M x
  have hxv : (EuclideanSpace.equiv (Fin n) ℂ).symm (M *ᵥ x) = root • x := by
    rw [hx]
    simp [hv]
  rw [hxv, norm_smul] at key
  have hxpos : 0 < ‖x‖ := by
    rw [norm_pos_iff, hx, Ne, ContinuousLinearEquiv.map_eq_zero_iff]
    exact hv0
  exact le_of_mul_le_mul_right key hxpos
