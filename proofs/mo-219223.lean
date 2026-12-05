import OMAStatements.S_mo_219223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219223.main := by
  intro ε hε
  refine ⟨fun x hx i j hij => lt_trans hε (hx i j hij), fun h => ?_⟩
  have hmem : (![0, ε] : Fin 2 → ℝ) ∈ OMA.S_mo_219223.config 0 := by
    intro i j hij
    have h1 : (0 : ℝ) ≠ ε := hε.ne
    have h2 : ε ≠ 0 := hε.ne'
    fin_cases i <;> fin_cases j <;> simp_all
  have h2 : ε < dist ((![0, ε] : Fin 2 → ℝ) 0) ((![0, ε] : Fin 2 → ℝ) 1) :=
    h hmem 0 1 (by decide)
  have h3 : dist ((![0, ε] : Fin 2 → ℝ) 0) ((![0, ε] : Fin 2 → ℝ) 1) = ε := by
    simp [Real.dist_eq, abs_of_pos hε]
  rw [h3] at h2
  exact lt_irrefl _ h2
