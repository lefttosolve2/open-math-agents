import OMAStatements.S_mo_324640

open MvPolynomial OMA.S_mo_324640 in
theorem OMA.solution : type_of% @OMA.S_mo_324640.main := by
  intro K _ _ a b c d e x y
  have hg : gM (minorMatrix (cat a b c d e)) x y =
      (x ^ 4 * (8 * a * c - 3 * b ^ 2) - 2 * x ^ 2 * y ^ 2 * (-24 * a * e - 3 * b * d + 2 * c ^ 2)
        - 4 * x ^ 3 * y * (b * c - 6 * a * d) - 4 * x * y ^ 3 * (c * d - 6 * b * e)
        - y ^ 4 * (3 * d ^ 2 - 8 * c * e)) / 48 := by
    simp only [gM, minorMatrix, cat, Fin.sum_univ_three, Matrix.of_apply, Matrix.det_fin_two,
      Matrix.submatrix_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  have hh : eval ![x, y] (hessDet (quartic a b c d e)) =
      3 * (x ^ 4 * (8 * a * c - 3 * b ^ 2) - 2 * x ^ 2 * y ^ 2 * (-24 * a * e - 3 * b * d + 2 * c ^ 2)
        - 4 * x ^ 3 * y * (b * c - 6 * a * d) - 4 * x * y ^ 3 * (c * d - 6 * b * e)
        - y ^ 4 * (3 * d ^ 2 - 8 * c * e)) := by
    have hnum : ∀ (i : Fin 2) (n : ℕ) [n.AtLeastTwo],
        pderiv i (OfNat.ofNat n : MvPolynomial (Fin 2) K) = 0 := by
      intro i n _
      have := Derivation.map_natCast (pderiv i : Derivation K (MvPolynomial (Fin 2) K)
        (MvPolynomial (Fin 2) K)) (OfNat.ofNat n)
      simpa only [Nat.cast_ofNat] using this
    simp [hessDet, quartic, pderiv_X, hnum]
    ring
  refine ⟨?_, ?_⟩
  · rw [hg, explicitH]
    ring
  · rw [hg, hh]
    ring
