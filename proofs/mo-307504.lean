import OMAStatements.S_mo_307504
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307504.main) := by
  intro h
  have hc := h 2 1 le_rfl le_rfl
  have hx : (![fun _ => 0, fun _ => 1] : Fin 2 → Fin 1 → ℝ) ∈
      {x : Fin 2 → Fin 1 → ℝ | Function.Injective x} := by
    intro a b hab
    have := congrFun hab 0
    fin_cases a <;> fin_cases b <;> first | rfl | (simp at this) | (norm_num at this)
  have hy : (![fun _ => 1, fun _ => 0] : Fin 2 → Fin 1 → ℝ) ∈
      {x : Fin 2 → Fin 1 → ℝ | Function.Injective x} := by
    intro a b hab
    have := congrFun hab 0
    fin_cases a <;> fin_cases b <;> first | rfl | (simp at this) | (norm_num at this)
  have hm := hc hx hy (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have h01 := @hm 0 1 (by funext j; simp)
  exact absurd h01 (by decide)
