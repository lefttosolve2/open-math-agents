import OMAStatements.S_mo_222255
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Disproof of `OMA.S_mo_222255.main`

We disprove the claim that every monotone, non-constant function `f : ℝ → ℝ` determines a finite
sequence of real numbers up to permutation via `c f x t = ∑ i, f (x i - t)`.

Taking `N = 2`, `f = id`, `x = fun _ => 0`, and `y = ![-1, 1]`, we have
`c id x t = -2 * t = c id y t` for every `t : ℝ`, yet `y 0 = -1` while `x i = 0` for all
`i : Fin 2`, so no permutation `σ` of `Fin 2` can satisfy `y = x ∘ σ`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222255.main) := by
  intro h
  let x : Fin 2 → ℝ := fun _ => 0
  let y : Fin 2 → ℝ := ![(-1 : ℝ), 1]
  have hxy : OMA.S_mo_222255.c id x = OMA.S_mo_222255.c id y := by
    funext t
    simp [OMA.S_mo_222255.c, Fin.sum_univ_two, x, y]
  obtain ⟨σ, hσ⟩ := h 2 id monotone_id ⟨0, 1, by norm_num⟩ x y hxy
  have h0 := congr_fun hσ 0
  simp only [Function.comp_apply, x, y, Matrix.cons_val_zero] at h0
  norm_num at h0
