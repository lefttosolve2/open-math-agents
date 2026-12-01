import OMAStatements.S_mo_324640
import Mathlib

/-!
Proof of mo-324640: both identities are polynomial identities; expand the `2 × 2` minors of the
catalecticant, the sum defining `g_M`, and the second partial derivatives of the quartic, and
compare with `ring`.
-/

open OMA.S_mo_324640 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_324640.main := by
  intro K _ _ a b c d e x y
  have hof : ∀ (i : Fin 2) (k : ℕ) [k.AtLeastTwo],
      pderiv i (OfNat.ofNat k : MvPolynomial (Fin 2) K) = 0 := by
    intro i k _
    rw [← map_ofNat (C : K →+* MvPolynomial (Fin 2) K) k]
    exact pderiv_C
  refine ⟨?_, ?_⟩
  · simp [gM, minorMatrix, cat, Fin.sum_univ_three, Matrix.det_fin_two, Matrix.submatrix,
      Fin.succAbove, explicitH]
    ring
  · simp [gM, minorMatrix, cat, Fin.sum_univ_three, Matrix.det_fin_two, Matrix.submatrix,
      Fin.succAbove, hessDet, quartic, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      Pi.single_apply, hof]
    ring
