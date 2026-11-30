import OMAStatements.S_mo_144367
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases

-- Problem: commuting matrices and invariant subspaces (MathOverflow 144367)
-- Upstream: statements/mo-144367.lean (declaration OMA.S_mo_144367.main)
-- A = 1 and B = diag(1, 2) commute; the line spanned by (1, 1) is invariant under A, not B.

namespace OMA.P144367

open OMA.S_mo_144367

noncomputable def B : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, 2] (by simp [Matrix.det_fin_two])

theorem B_val : (B : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 2] := rfl

noncomputable def W : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![1, 1]}

theorem invA : Invariant ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) W := by
  intro v hv
  simpa using hv

theorem not_invB : ¬ Invariant (B : Matrix (Fin 2) (Fin 2) ℝ) W := by
  intro h
  have h1 := h ![1, 1] (Submodule.subset_span rfl)
  rw [B_val] at h1
  simp only [W, Submodule.mem_span_singleton] at h1
  obtain ⟨a, ha⟩ := h1
  have e0 := congrFun ha 0
  have e1 := congrFun ha 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  linarith

end OMA.P144367

open OMA.P144367 OMA.S_mo_144367 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144367.main) := by
  intro h
  have := (h 2 1 B (by simp) W).1 invA
  exact not_invB this
