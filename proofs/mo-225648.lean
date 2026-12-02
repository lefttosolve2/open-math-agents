import OMAStatements.S_mo_225648
import Mathlib

open OMA.S_mo_225648

theorem OMA.sum225648 (E : Finset (Fin 3)) (g : Fin 3 → ℝ) :
    ∑ j ∈ E, g j = (if (0 : Fin 3) ∈ E then g 0 else 0) + (if (1 : Fin 3) ∈ E then g 1 else 0)
      + (if (2 : Fin 3) ∈ E then g 2 else 0) := by
  have h : ∑ j ∈ E, g j = ∑ j, (if j ∈ E then g j else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h, Fin.sum_univ_three]

theorem OMA.solution : type_of% @OMA.S_mo_225648.main := by
  refine ⟨fun x j => if x = 0 then (if j = 0 then 1 / 2 else if j = 1 then 3 / 10 else 1 / 5)
      else (if j = 0 then 1 / 5 else if j = 1 then 1 / 2 else 3 / 10),
    fun j => if j = 0 then 2 / 5 else if j = 1 then 7 / 20 else 1 / 4, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases x <;> fin_cases i <;> simp <;> norm_num
    · rw [Fin.sum_univ_three]
      fin_cases x <;> simp <;> norm_num
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> norm_num
    · rw [Fin.sum_univ_three]
      simp
      norm_num
  · intro E
    rw [OMA.sum225648 E, Fin.exists_fin_two, Fin.exists_fin_two]
    simp only [OMA.sum225648 E]
    by_cases h0 : (0 : Fin 3) ∈ E <;> by_cases h1 : (1 : Fin 3) ∈ E <;>
      by_cases h2 : (2 : Fin 3) ∈ E <;> simp [h0, h1, h2] <;> norm_num
  · rintro ⟨μ, ⟨hμ0, hμ1⟩, hν⟩
    have e0 := hν 0
    have e1 := hν 1
    rw [Fin.sum_univ_two] at hμ1 e0 e1
    simp at e0 e1
    linarith
