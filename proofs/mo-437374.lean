import OMAStatements.S_mo_437374
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437374.main := by
  intro a
  have hc : ∀ (i : Fin 3) (n : ℕ),
      MvPolynomial.pderiv i ((n : ℕ) : MvPolynomial (Fin 3) ℝ) = 0 :=
    fun i n => Derivation.map_natCast _ n
  have h2 : ∀ i : Fin 3, MvPolynomial.pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 :=
    fun i => by simpa using hc i 2
  have h3 : ∀ i : Fin 3, MvPolynomial.pderiv i (3 : MvPolynomial (Fin 3) ℝ) = 0 :=
    fun i => by simpa using hc i 3
  simp only [Fin.sum_univ_three, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, smul_eq_mul, h2, h3]
  simp [h2, h3]
  ring
