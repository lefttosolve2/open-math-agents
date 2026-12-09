import Mathlib

/-!
# The maximum number of independent quadrics in MathOverflow 410166

The question asks for the largest number of linearly independent complex quadrics in five
variables whose common zero locus has a positive-dimensional connected component spanning
projective four-space. The maximum is six.

The degree-one and degree-two homogeneous submodules give the linear forms and quadrics.
The common vanishing locus and its connected component use the Zariski topology of
`ProjectiveSpectrum`. Over the algebraically closed field ℂ, the projective Nullstellensatz
identifies the classical projective space with the closed points of this spectrum.
Every closed subset is the closure of its closed points, and the resulting correspondence
of closed subsets preserves connected components, irreducibility, Krull dimension, and
containment in hyperplanes. Here the zero locus includes all relevant homogeneous primes.

The author reports six in the answer at https://math.stackexchange.com/a/4327782 and cites
Proposition 12.18 of Joe Harris's course notes by Akhil Mathew
(https://math.uchicago.edu/~amathew/287y.pdf, p. 73). The classical bound for an irreducible
nondegenerate curve in projective r-space is at least 2r + 1 independent conditions on
quadrics. The argument here treats the connected, possibly reducible component in the question.
-/

namespace OMA.S_mo_410166

abbrev R := MvPolynomial (Fin 5) ℂ
abbrev grade := MvPolynomial.homogeneousSubmodule (Fin 5) ℂ
noncomputable instance : GradedAlgebra grade := MvPolynomial.gradedAlgebra
abbrev LinearForm := grade 1
abbrev Quadric := grade 2

theorem main :
    IsGreatest
      {k : ℕ | ∃ q : Fin k → Quadric, LinearIndependent ℂ q ∧
        let Z := ProjectiveSpectrum.zeroLocus grade (Set.range (fun i => (q i : R)))
        ∃ x ∈ Z,
          let C := connectedComponentIn Z x
          0 < topologicalKrullDim (↥C) ∧
            ∀ l : LinearForm, l ≠ 0 →
              ¬ C ⊆ ProjectiveSpectrum.zeroLocus grade ({(l : R)} : Set R)}
      6 := by
  sorry

end OMA.S_mo_410166
