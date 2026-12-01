import OMAStatements.S_mo_306159
import Mathlib

open OMA.S_mo_306159

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306159.main) := by
  intro H
  have hinj : Function.Injective (![-1, 0, 1] : Fin 3 → ℝ) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> norm_num at h
  obtain ⟨A, B, h⟩ := H (Fin 3) (fun _ => 1 / 3) (fun _ => by norm_num)
    (by simp [Fin.sum_univ_three]) ![-1, 0, 1] 0 ![1, -2, 1] hinj
    (by simp [Fin.sum_univ_three]) (by simp) (by simp [Fin.sum_univ_three]; norm_num)
  have := h 1
  simp at this
