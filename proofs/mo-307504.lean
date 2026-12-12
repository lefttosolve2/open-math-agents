import OMAStatements.S_mo_307504
import Mathlib

namespace OMA.P_mo_307504

/-- The midpoint of the injective maps `i ↦ i` and `i ↦ 1 - i` on `Fin 2` is constant, hence not injective. -/
theorem not_convex : ¬ Convex ℝ {x : Fin 2 → Fin 1 → ℝ | Function.Injective x} := by
  intro hc
  have hx : Function.Injective (fun (i : Fin 2) (_ : Fin 1) => ((i : ℕ) : ℝ)) := by
    intro i j h
    have h0 := congrFun h 0
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h0)
  have hy : Function.Injective (fun (i : Fin 2) (_ : Fin 1) => 1 - ((i : ℕ) : ℝ)) := by
    intro i j h
    have h0 := congrFun h 0
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h0)
  have hm := hc hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  apply h01
  apply hm
  funext k
  simp

end OMA.P_mo_307504

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307504.main) := by
  intro h
  exact OMA.P_mo_307504.not_convex (h 2 1 le_rfl le_rfl)
