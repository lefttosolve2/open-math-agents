import OMAStatements.S_mo_250209
import Mathlib

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_250209.main := by
  intro R B S _ _ _ _ _ _ _ _ b t
  letI : Module.Free S (S ⊗[R] B) := Module.free_of_flat_of_isLocalRing
  intro bS
  rw [LinearMap.eval_charpoly, ← LinearMap.isUnit_iff_isUnit_det]
  have e : algebraMap S (Module.End S (S ⊗[R] B)) t - Algebra.lmul S (S ⊗[R] B) bS =
      Algebra.lmul S (S ⊗[R] B) (algebraMap S (S ⊗[R] B) t - bS) := by
    rw [map_sub, AlgHom.commutes]
  rw [e]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := ((Module.End.isUnit_iff _).1 h).2 1
    exact isUnit_iff_exists_inv.2 ⟨y, by simpa [sub_mul] using hy⟩
  · intro h
    exact h.map (Algebra.lmul S (S ⊗[R] B))
