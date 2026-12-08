import OMAStatements.S_mo_36998
import Mathlib

open Matrix ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_36998.main := by
  intro d T S
  have hL : ∀ c : ℂ, (T - S) c = c • (T - S) 1 := by
    intro c
    rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
  unfold OMA.S_mo_36998.CompletelyPositive
  constructor
  · intro h
    have h1 := (h 1 1 PosSemidef.one).submatrix (fun i : Fin d => ((0 : Fin 1), i))
    convert h1 using 1
    ext i j
    simp [Matrix.submatrix, Matrix.of_apply]
  · intro h n M hM
    have hk := hM.kronecker h
    have e : (fun (i j : Fin n × Fin d) => (T - S) (M i.1 j.1) i.2 j.2) =
        kroneckerMap (· * ·) M ((T - S) 1) := by
      ext i j
      rw [hL]
      simp [Matrix.kroneckerMap_apply]
    rw [e]; exact hk
