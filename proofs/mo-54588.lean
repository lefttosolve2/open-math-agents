import OMAStatements.S_mo_54588
import Mathlib

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_54588.main) := by
  intro h
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  obtain ⟨r, hr, hb⟩ := h 3 P (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [P])
    (fun i => by fin_cases i <;> norm_num [P, Fin.sum_univ_three])
    ⟨0, by norm_num [P], fun i hi => by fin_cases i <;> first | rfl | norm_num [P] at hi⟩
  have hmem : (-1 : ℂ) ∈ ((P.map Complex.ofReal).charpoly.roots).erase 1 := by
    rw [Multiset.mem_erase_of_ne (by norm_num), mem_roots (Matrix.charpoly_monic _).ne_zero]
    simp [IsRoot, P, Matrix.charpoly, Matrix.det_fin_three]
  have := hb (-1) hmem
  norm_num at this; linarith
