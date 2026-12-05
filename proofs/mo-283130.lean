import OMAStatements.S_mo_283130
import Mathlib

/-!
# Proof of OMA.S_mo_283130.main

We verify the coordinate-free action of linear maps on tensor squares and exterior powers,
unique matrix representation via `LinearMap.toMatrix`, and matrix transposition under dualizing
via `Module.Basis.dualBasis`.
-/

open scoped TensorProduct Matrix

theorem OMA.solution : type_of% @OMA.S_mo_283130.main := by
  constructor
  · intro K V W _ _ _ _ _ f n
    constructor
    · intro v v'
      exact TensorProduct.map_tmul f f v v'
    · intro vs
      simp [exteriorPower.map]
      rfl
  · intro K V W _ _ _ _ _ m n b c
    constructor
    · intro A
      refine ⟨(LinearMap.toMatrix b c).symm A, (LinearMap.toMatrix b c).apply_symm_apply A,
        fun g hg => ?_⟩
      rw [← hg, (LinearMap.toMatrix b c).symm_apply_apply g]
    · intro f
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply]
      simp [Module.Basis.dualBasis_repr, Module.Dual.transpose_apply, Module.Basis.coord_apply]
