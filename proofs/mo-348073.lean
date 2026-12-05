import OMAStatements.S_mo_348073
import Mathlib

/-!
# Proof for MO 348073 (No vector log-transform linearizing invertible matrix actions)

Any injective map `f : (Fin 2 → ℝ) → B` turning each invertible matrix `A` into a constant
translation `+ c` on nonzero vectors must satisfy `c = 0` for the shear matrix
`A = !![1, 1; 0, 1]` because `A *ᵥ ![1, 0] = ![1, 0]`, which then forces
`f ![1, 1] = f (A *ᵥ ![0, 1]) = f ![0, 1]`, contradicting injectivity of `f`.
-/

open Matrix

/-- Proof of `OMA.S_mo_348073.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  intro B _ ⟨f, hf_inj, hf_map⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  rcases hf_map A hdet with ⟨c, hc⟩
  let v : Fin 2 → ℝ := ![1, 0]
  have hv0 : v ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    norm_num [v] at h0
  have hAv : A *ᵥ v = v := by
    ext i
    fin_cases i <;> simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcv : f v + c = f v := by
    rw [← hc v hv0, hAv]
  have hc0 : c = 0 := add_left_cancel (hcv.trans (add_zero (f v)).symm)
  let w : Fin 2 → ℝ := ![0, 1]
  have hw0 : w ≠ 0 := by
    intro h
    have h1 := congr_fun h 1
    norm_num [w] at h1
  have hAw : A *ᵥ w = ![1, 1] := by
    ext i
    fin_cases i <;> simp [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfeq : f ![1, 1] = f w := by
    calc f ![1, 1] = f (A *ᵥ w) := by rw [hAw]
      _ = f w + c := hc w hw0
      _ = f w := by rw [hc0, add_zero]
  have hvec : (![1, 1] : Fin 2 → ℝ) = w := hf_inj hfeq
  have h0 := congr_fun hvec 0
  norm_num [w] at h0
