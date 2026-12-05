import OMAStatements.S_mo_250209

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_250209.main := by
  intro R B S _ _ _ _ _ _ _ _ b t bS
  have : Module.Free S (S ⊗[R] B) := Module.free_of_flat_of_isLocalRing
  let m := Algebra.lmul S (S ⊗[R] B)
  have hsub : m (algebraMap S (S ⊗[R] B) t - bS) =
      algebraMap S (Module.End S (S ⊗[R] B)) t - m bS := by exact (map_sub m _ _).trans (congrArg (fun e => e - m bS) (m.commutes t))
  rw [LinearMap.eval_charpoly, ← hsub, ← LinearMap.isUnit_iff_isUnit_det, Algebra.lmul_isUnit_iff]
