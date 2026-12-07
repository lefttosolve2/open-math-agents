import OMAStatements.S_mo_374989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_374989.main := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact (hasDerivAt_id x).neg.add ((Real.hasDerivAt_sin x).const_mul 2)
  · intro x y
    simpa [Real.dist_eq, Function.comp_def, smul_eq_mul] using
      ((lipschitzWith_smul (2 : ℝ)).comp Real.lipschitzWith_cos).dist_le_mul x y
  · rw [Real.sin_zero, Real.sin_pi, Real.sin_pi_div_two]
    linarith
  · rintro ⟨x, hx, hmin⟩
    have h := hmin (x + 5) (by linarith)
    linarith [Real.neg_one_le_sin x, Real.sin_le_one (x + 5)]
