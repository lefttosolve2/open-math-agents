import OMAStatements.S_mse_3213768
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3213768.main := by
  rintro R _ ⟨f, g, hf, hg, hfg⟩
  by_contra hR
  push_neg at hR
  have h1 : f.leadingCoeff * g.leadingCoeff ≠ 0 :=
    hR _ _ (Polynomial.leadingCoeff_ne_zero.mpr hf) (Polynomial.leadingCoeff_ne_zero.mpr hg)
  have h2 := Polynomial.leadingCoeff_mul' h1
  rw [hfg, Polynomial.leadingCoeff_zero] at h2
  exact h1 h2.symm
