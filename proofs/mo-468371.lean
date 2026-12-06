import OMAStatements.S_mo_468371
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open OMA.S_mo_468371

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  intro ⟨hcomm, _⟩
  have heq := congrFun (hcomm Prod.fst differentiable_fst) (0, 0)
  have hV : V Prod.fst = fun p : ℂ × ℂ => p.1 * Complex.exp p.2 := by
    funext p
    simp [V, dx, dy]
  have hU : U Prod.fst = fun p : ℂ × ℂ => Complex.exp p.2 := by
    funext p
    simp [U, dx]
  rw [hV, hU] at heq
  simp [U, V, dx, dy, Complex.deriv_exp] at heq
  norm_num at heq
