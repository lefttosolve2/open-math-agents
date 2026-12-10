import OMAStatements.S_mo_437374

open OMA.S_mo_437374

private lemma pderiv_natCast_fin3 (i : Fin 3) (n : ℕ) :
    MvPolynomial.pderiv i (n : MvPolynomial (Fin 3) ℝ) = 0 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Nat.cast_succ, map_add, ih, zero_add]
      have h1 : (1 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C (1 : ℝ) := by
        simp
      rw [h1]
      exact MvPolynomial.pderiv_C

private lemma pderiv_three_fin3 (i : Fin 3) :
    MvPolynomial.pderiv i (3 : MvPolynomial (Fin 3) ℝ) = 0 := by
  simpa using pderiv_natCast_fin3 i 3

theorem OMA.solution : type_of% @OMA.S_mo_437374.main := by
  intro a
  dsimp only
  simp [Fin.sum_univ_three, pderiv_three_fin3, pow_succ]; ring_nf
