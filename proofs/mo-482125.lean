import OMAStatements.S_mo_482125
import Mathlib

private lemma recipDeriv (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-(1 : ℝ) / (1 + x)^2) x := by
  have hd : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  exact hd.fun_inv (by dsimp; linarith)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482125.main) := by
  intro h
  apply h 1 zero_lt_one
  refine ⟨fun t => (1 + t)⁻¹, ?_, by norm_num, ?_⟩
  · intro x hx
    refine ⟨(recipDeriv x hx).differentiableAt, ?_⟩
    rw [(recipDeriv x hx).deriv]
    field_simp [show 1 + x ≠ 0 by linarith]
    ring
  · simpa using (recipDeriv 0 le_rfl).deriv
