import OMAStatements.S_mo_237041
import Mathlib

/-!
# Proof of MO 237041: Rank-one bound for geometric partial Hankel matrices

Every column of `A i j = t ^ (i.val + j.val)` is a scalar multiple of `u i = t ^ i.val`,
so `A.mulVecLin.range ≤ Submodule.span ℚ {u}`, yielding `A.rank ≤ 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_237041.main := by
  intro n m t
  let A : Matrix (Fin n) (Fin m) ℚ := fun i j => t ^ (i.val + j.val)
  let u : Fin n → ℚ := fun i => t ^ i.val
  have hrange : LinearMap.range A.mulVecLin ≤ Submodule.span ℚ {u} := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨∑ j : Fin m, t ^ j.val * x j, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, A, u,
      pow_add]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  calc
    A.rank = Module.finrank ℚ (LinearMap.range A.mulVecLin) := rfl
    _ ≤ Module.finrank ℚ (Submodule.span ℚ ({u} : Set (Fin n → ℚ))) :=
      Submodule.finrank_mono hrange
    _ ≤ 1 := by
      simpa using (finrank_span_le_card ({u} : Set (Fin n → ℚ)))
