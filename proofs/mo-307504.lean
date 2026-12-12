import OMAStatements.S_mo_307504
import Mathlib

-- Problem: Convexity of the configuration space of distinct n-tuples in R^d
-- Upstream: statements/mo-307504.lean (declaration OMA.S_mo_307504.main)
-- Credit: @taka12167

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307504.main) := by
  intro h
  have hc := h 2 1 le_rfl le_rfl
  let a : Fin 2 → Fin 1 → ℝ := fun i _ => (i : ℝ)
  let b : Fin 2 → Fin 1 → ℝ := fun i _ => 1 - (i : ℝ)
  have ha : Function.Injective a := by
    intro i j hij
    have := congrFun hij 0
    simp only [a] at this
    exact Fin.ext (by exact_mod_cast this)
  have hb : Function.Injective b := by
    intro i j hij
    have := congrFun hij 0
    simp only [b] at this
    exact Fin.ext (by have : (i : ℝ) = j := by linarith
                      exact_mod_cast this)
  have hm := hc ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h01 : ((1/2 : ℝ) • a + (1/2 : ℝ) • b) 0 = ((1/2 : ℝ) • a + (1/2 : ℝ) • b) 1 := by
    funext k
    simp [a, b]
  exact absurd (hm h01) (by decide)
