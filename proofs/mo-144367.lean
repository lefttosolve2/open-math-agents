import OMAStatements.S_mo_144367
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Disproof of MathOverflow 144367

We refute the false statement that commuting matrices in `GL(d, ℝ)` must share all invariant
subspaces. Taking `d = 2`, `A = 1`, and `B = !![0, 1; 1, 0]`, we have `A * B = B * A`, and the
1-dimensional subspace `W = { v | v 1 = 0 }` is `A`-invariant, whereas `B *ᵥ ![1, 0] = ![0, 1] ∉ W`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144367.main) := by
  intro hmain
  let Bmat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hBsq : Bmat * Bmat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Bmat, Matrix.mul_apply, Fin.sum_univ_two]
  let B : GL (Fin 2) ℝ :=
    { val := Bmat
      inv := Bmat
      val_inv := hBsq
      inv_val := hBsq }
  let W : Submodule ℝ (Fin 2 → ℝ) :=
    { carrier := { v | v 1 = 0 }
      zero_mem' := rfl
      add_mem' := fun {u v} hu hv => by simp only [Set.mem_setOf_eq, Pi.add_apply] at *; linarith
      smul_mem' := fun c {v} hv => by simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at *; simp [hv] }
  have hcomm : (1 : GL (Fin 2) ℝ) * B = B * 1 := by simp
  have hA : OMA.S_mo_144367.Invariant ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) W := by
    intro v hv
    simpa using hv
  have hB := (hmain 2 1 B hcomm W).mp hA
  have hv_mem : (![1, 0] : Fin 2 → ℝ) ∈ W := rfl
  have hw_mem : Bmat.mulVec ![1, 0] ∈ W := hB ![1, 0] hv_mem
  have h1 : (Bmat.mulVec ![1, 0]) 1 = 0 := hw_mem
  simp [Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
