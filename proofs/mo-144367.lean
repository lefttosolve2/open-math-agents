import OMAStatements.S_mo_144367
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.NormNum

namespace OMA.P_mo_144367

open OMA.S_mo_144367

theorem disproof :
    ¬ (∀ (d : ℕ) (A B : GL (Fin d) ℝ), A * B = B * A →
      ∀ W : Submodule ℝ (Fin d → ℝ),
        (Invariant (A : Matrix (Fin d) (Fin d) ℝ) W ↔ Invariant (B : Matrix (Fin d) (Fin d) ℝ) W)) := by
  intro hall
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hS2 : S * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  let B : GL (Fin 2) ℝ := ⟨S, S, hS2, hS2⟩
  let e0 : Fin 2 → ℝ := ![1, 0]
  let W : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {e0}
  have hiff := hall 2 1 B (by simp) W
  have hAinv : Invariant ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) W := by
    intro v hv
    simpa [Matrix.one_mulVec] using hv
  have hBinv : Invariant (B : Matrix (Fin 2) (Fin 2) ℝ) W := hiff.mp hAinv
  have he0W : e0 ∈ W := Submodule.subset_span (Set.mem_singleton e0)
  have hBe0 : (B : Matrix (Fin 2) (Fin 2) ℝ).mulVec e0 ∈ W := hBinv e0 he0W
  rw [Submodule.mem_span_singleton] at hBe0
  rcases hBe0 with ⟨c, hc⟩
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [B, S, e0, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1
  norm_num at h0 h1

end OMA.P_mo_144367

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144367.main) :=
  OMA.P_mo_144367.disproof
