import OMAStatements.S_mo_262518
import Mathlib

/-!
# Proof of mo-262518

Exhibits `A = I`, `B = I + E₀₀`, `C = I + E₀₁` over `ℝ`. Since the second row of `M A B C x`
is `x 1` times the third row `(1, 1, 1)`, `det (M A B C x) = 0` for all `x`, while `![A, B, C]`
is linearly independent.
-/

namespace OMA.MO262518Proof

open OMA.S_mo_262518

private def A0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
private def B0 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
private def C0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

private lemma det_M0 (x : Fin 2 → ℝ) : (M A0 B0 C0 x).det = 0 := by
  rw [Matrix.det_fin_three]
  simp [M, A0, B0, C0, Matrix.mulVec, dotProduct]

private lemma linIndep0 : LinearIndependent ℝ ![A0, B0, C0] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h00 := congr_fun (congr_fun hc 0) 0
  have h01 := congr_fun (congr_fun hc 0) 1
  have h11 := congr_fun (congr_fun hc 1) 1
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul,
    A0, B0, C0, Matrix.of_apply] at h00 h01 h11
  fin_cases i <;> dsimp <;> linarith

end OMA.MO262518Proof

open OMA.MO262518Proof in
theorem OMA.solution : type_of% @OMA.S_mo_262518.main := by
  intro h
  exact h A0 B0 C0 ⟨1, one_pos, fun x _ => det_M0 x⟩ linIndep0
