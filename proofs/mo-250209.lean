import OMAStatements.S_mo_250209

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_250209.main := by
  intro R B S _ _ _ _ _ _ _ _ b t
  letI : Module.Free S (S ⊗[R] B) := Module.free_of_flat_of_isLocalRing
  dsimp only
  rw [LinearMap.eval_charpoly, ← LinearMap.isUnit_iff_isUnit_det,
    ← (Algebra.lmul S (S ⊗[R] B)).commutes t, ← map_sub, Algebra.lmul_isUnit_iff]
