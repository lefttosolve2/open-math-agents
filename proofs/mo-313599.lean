import OMAStatements.S_mo_313599
import Mathlib

open OMA.S_mo_313599

theorem OMA.solution : type_of% @OMA.S_mo_313599.main := by
  intro g hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · have h : (Finset.univ.filter (fun t : Fin 1 → Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
        (List.ofFn (fun i => (t i).1 * (t i).2 * (t i).1⁻¹ * (t i).2⁻¹)).prod = 1)).card = 18 := by decide +kernel
    rw [h]; norm_num
  · have h : (Finset.univ.filter (fun t : Fin 2 → Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
        (List.ofFn (fun i => (t i).1 * (t i).2 * (t i).1⁻¹ * (t i).2⁻¹)).prod = 1)).card = 486 := by decide +kernel
    rw [h]; norm_num
