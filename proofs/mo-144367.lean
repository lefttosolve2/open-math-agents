import OMAStatements.S_mo_144367
import Mathlib

-- Disproof against a statement another account has sent (pull request 132176); not merged yet.
-- The identity commutes with diag(1, 2); the line spanned by (1, 1) is invariant under the
-- identity but diag(1, 2) sends (1, 1) to (1, 2), which is not on that line.

open OMA.S_mo_144367

noncomputable def OMA144367.B : GL (Fin 2) ℝ :=
  ⟨Matrix.diagonal ![1, 2], Matrix.diagonal ![1, 1 / 2],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> norm_num,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> norm_num⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144367.main) := by
  intro h
  have hc : (1 : GL (Fin 2) ℝ) * OMA144367.B = OMA144367.B * 1 := by rw [one_mul, mul_one]
  have key := (h 2 1 OMA144367.B hc (Submodule.span ℝ {![1, 1]})).mp (by
    intro v hv
    simpa using hv)
  have hmem : (![1, 1] : Fin 2 → ℝ) ∈ Submodule.span ℝ {![1, 1]} := Submodule.subset_span rfl
  have himg := key _ hmem
  have hBv : (OMA144367.B : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 1] = ![1, 2] := by
    ext i; fin_cases i <;> simp [OMA144367.B, Matrix.mulVec_diagonal]
  rw [hBv, Submodule.mem_span_singleton] at himg
  obtain ⟨a, ha⟩ := himg
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp at h0 h1
  linarith
