import Mathlib

/-!
# Maximum number of quadrics with a positive-dimensional nondegenerate component

Source: https://mathoverflow.net/questions/410166

The proposed maximum is six. Connectedness and dimension are taken in the
Zariski topology on complex projective space.
-/

namespace OMA.S_mo_410166

abbrev ProjectiveFourSpace := Projectivization ℂ (Fin 5 → ℂ)

abbrev Form := MvPolynomial (Fin 5) ℂ

/-- For a homogeneous form, vanishing is independent of the representative. -/
def zeroLocus (f : Form) : Set ProjectiveFourSpace :=
  {p | MvPolynomial.eval p.rep f = 0}

/-- Complements of homogeneous zero loci generate the projective Zariski topology. -/
def zariskiTopology : TopologicalSpace ProjectiveFourSpace :=
  TopologicalSpace.generateFrom
    {U | ∃ (d : ℕ) (f : Form), f.IsHomogeneous d ∧ U = (zeroLocus f)ᶜ}

/-- The common zero locus has a positive-dimensional connected component
that is contained in no projective hyperplane. -/
def HasNondegenerateComponent {k : ℕ} (Q : Fin k → Form) : Prop :=
  letI := zariskiTopology
  let Z : Set ProjectiveFourSpace := ⋂ i, zeroLocus (Q i)
  ∃ p : Z,
    let C := connectedComponent p
    0 < topologicalKrullDim ↥C ∧
      ∀ f : Form, f ≠ 0 → f.IsHomogeneous 1 →
        ∃ q : C, q.val.val ∉ zeroLocus f

theorem main :
    IsGreatest
      {k : ℕ | ∃ Q : Fin k → Form,
        LinearIndependent ℂ Q ∧ (∀ i, (Q i).IsHomogeneous 2) ∧
          HasNondegenerateComponent Q}
      6 := by
  sorry

end OMA.S_mo_410166
