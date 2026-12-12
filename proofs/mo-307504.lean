import OMAStatements.S_mo_307504
import Mathlib

-- Disproof of mo-307504 (as formalized)
-- Credit: @shingokmg
-- Method: x i = (i, …, i) and y = x ∘ swap 0 1 are injective configurations, but their midpoint
-- puts points 0 and 1 both at (1/2, …, 1/2), so the set of injective configurations is not convex.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307504.main) := by
  intro h
  have hc := h 2 1 le_rfl le_rfl
  let x : Fin 2 → Fin 1 → ℝ := fun i _ => (i.val : ℝ)
  let y : Fin 2 → Fin 1 → ℝ := fun i _ => ((Equiv.swap (0 : Fin 2) 1 i).val : ℝ)
  have hx : Function.Injective x := by
    intro i j hij
    have := congrFun hij 0
    simp only [x, Nat.cast_inj] at this
    exact Fin.ext this
  have hy : Function.Injective y := by
    intro i j hij
    have := congrFun hij 0
    simp only [y, Nat.cast_inj] at this
    exact (Equiv.swap (0 : Fin 2) 1).injective (Fin.ext this)
  have hm := hc hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h01 : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 0 = ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 1 := by
    funext k
    simp [x, y, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact absurd (hm h01) (by decide)
