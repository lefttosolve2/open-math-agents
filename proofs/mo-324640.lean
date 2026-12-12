import OMAStatements.S_mo_324640
open OMA.S_mo_324640 MvPolynomial
 theorem OMA.solution : type_of% @OMA.S_mo_324640.main := by
  intro K _ _ a b c d e x y
  have hg : explicitH a b c d e x y = 48 * gM (minorMatrix (cat a b c d e)) x y := by
    simp [explicitH, gM, minorMatrix, cat, Fin.sum_univ_succ, Matrix.det_fin_two, Matrix.submatrix, Fin.succAbove]
    <;> ring
  refine ⟨hg, ?_⟩
  rw [← hg]
  have h2 (i : Fin 2) : pderiv i (2 : MvPolynomial (Fin 2) K) = 0 := Derivation.map_natCast _ 2
  have h3 (i : Fin 2) : pderiv i (3 : MvPolynomial (Fin 2) K) = 0 := Derivation.map_natCast _ 3
  have h4 (i : Fin 2) : pderiv i (4 : MvPolynomial (Fin 2) K) = 0 := Derivation.map_natCast _ 4
  simp [hessDet, quartic, h2, h3, h4, explicitH]
  <;> ring
