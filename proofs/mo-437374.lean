import OMAStatements.S_mo_437374

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_437374.main := by
  intro a
  dsimp
  rw [Fin.sum_univ_three]
  have htwo (i : Fin 3) : pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 :=
    (pderiv i).map_natCast 2
  have hthree (i : Fin 3) : pderiv i (3 : MvPolynomial (Fin 3) ℝ) = 0 :=
    (pderiv i).map_natCast 3
  norm_num [pderiv_mul, pderiv_pow, pderiv_X, pderiv_C_mul, Pi.single_apply,
    htwo, hthree, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring
