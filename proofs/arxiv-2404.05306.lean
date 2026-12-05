import OMAStatements.S_arxiv_2404_05306
import Mathlib

/-!
Evaluating the polynomial covariance matrix at a parameter `t` commutes with taking a submatrix
and a determinant. So the minor of `covariance t` is the value at `t` of the polynomial minor,
that is the product of the values of the factors `f l`. A product of real numbers vanishes
exactly when one factor does, which gives both inclusions.
-/

open OMA.S_arxiv_2404_05306 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05306.main := by
  intro n k m E _ _ i j K _ _ _ _ f _ hdet
  have key : ∀ t : Parameters E → ℝ,
      ((covariance t).submatrix (Fin.cons i K) (Fin.cons j K)).det =
        ∏ l, MvPolynomial.eval t (f l) := by
    intro t
    have e : (covariance t).submatrix (Fin.cons i K) (Fin.cons j K) =
        (MvPolynomial.eval t).mapMatrix
          ((covariancePolynomial E).submatrix (Fin.cons i K) (Fin.cons j K)) := rfl
    rw [e, ← RingHom.map_det, hdet, map_prod]
  ext A
  constructor
  · rintro ⟨hA, ⟨t, rfl⟩, h0⟩
    rw [key t, Finset.prod_eq_zero_iff] at h0
    obtain ⟨l, _, hl⟩ := h0
    exact ⟨Set.mem_iUnion.mpr ⟨l, t, hl, rfl⟩, hA⟩
  · rintro ⟨hU, hA⟩
    obtain ⟨l, t, hl, rfl⟩ := Set.mem_iUnion.mp hU
    exact ⟨hA, ⟨t, rfl⟩, (key t).trans (Finset.prod_eq_zero (Finset.mem_univ l) hl)⟩
