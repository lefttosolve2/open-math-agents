import OMAStatements.S_mo_144367
import Mathlib
open OMA.S_mo_144367
namespace OMAAux_S_mo_144367

theorem main_aux : ¬ (∀ (d : ℕ) (A B : GL (Fin d) ℝ), A * B = B * A →
      ∀ W : Submodule ℝ (Fin d → ℝ),
        (Invariant (A : Matrix (Fin d) (Fin d) ℝ) W ↔ Invariant (B : Matrix (Fin d) (Fin d) ℝ) W)) := by
  intro h
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hS : S * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  let B : GL (Fin 2) ℝ := ⟨S, S, hS, hS⟩
  have := h 2 1 B (by rw [one_mul, mul_one]) (Submodule.span ℝ {Pi.single 0 1})
  have h1 : Invariant ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) (Submodule.span ℝ {Pi.single 0 1}) := by
    intro v hv
    simpa using hv
  have h2 := this.mp h1 (Pi.single 0 1) (Submodule.mem_span_singleton_self _)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h2
  have := congrFun ha 1
  simp [B, S] at this
end OMAAux_S_mo_144367

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144367.main) := by exact @OMAAux_S_mo_144367.main_aux
