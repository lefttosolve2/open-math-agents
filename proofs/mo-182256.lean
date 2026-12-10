import OMAStatements.S_mo_182256
import Mathlib
open OMA.S_mo_182256 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_182256.main := by
  intro d M N
  have p1 : ∀ M N : Matrix (Fin d) (Fin d) ℝ,
      rowSimplex (M * N) = N.vecMulLinear '' rowSimplex M := by
    intro M N
    unfold rowSimplex
    rw [LinearMap.image_convexHull, Set.image_insert_eq, map_zero, ← Set.range_comp]
    rfl
  refine ⟨p1 M N, ?_, ?_⟩
  · intro u v
    show (u ᵥ* Mᵀ) ⬝ᵥ v = u ⬝ᵥ (v ᵥ* M)
    rw [vecMul_transpose, dotProduct_comm u, ← dotProduct_mulVec, dotProduct_comm]
  · intro h
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
    refine ⟨?_, ?_⟩
    · rw [← p1, mul_nonsing_inv M hu]
    · intro i
      have := congrFun (nonsing_inv_mul M hu) i
      show (M⁻¹ i) ᵥ* M = (1 : Matrix (Fin d) (Fin d) ℝ) i
      rw [← this]
      rfl
