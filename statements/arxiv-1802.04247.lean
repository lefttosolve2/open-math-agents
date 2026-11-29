import Mathlib

namespace OMA.S_arxiv_1802_04247

/-- The formal Jacobian matrix of a polynomial map in `n` variables. -/
noncomputable def jacobian {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) R) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  fun i j => MvPolynomial.pderiv j (f i)

/-- Proposition 4 of Wodson Mendson, *Some arithmetic aspects of polynomial maps*
(https://arxiv.org/abs/1802.04247). A local domain with infinite residue field
is unimodular: the residue-field zero locus of a polynomial map with Jacobian
determinant one is a proper subset of affine space. -/
theorem main :
    ∀ (R : Type*) [CommRing R] [NoZeroDivisors R] [IsLocalRing R]
      [Infinite (IsLocalRing.ResidueField R)] (n : ℕ), 0 < n →
      ∀ f : Fin n → MvPolynomial (Fin n) R, (jacobian f).det = 1 →
        ∃ (x : Fin n → IsLocalRing.ResidueField R) (i : Fin n),
          MvPolynomial.eval x (MvPolynomial.map (IsLocalRing.residue R) (f i)) ≠ 0 := by
  sorry

end OMA.S_arxiv_1802_04247
