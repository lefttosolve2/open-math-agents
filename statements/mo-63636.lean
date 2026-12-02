import Mathlib

/-!
# MathOverflow 63636: is a Lie group structure on an abstract group unique?

Source: https://mathoverflow.net/questions/63636
Credit: @mjkang-estrella

The question first asks, in an open-ended way, how one can tell whether an abstract group admits a
Lie group structure; that first part is not a single precise claim and is not formalized here. Its
precise follow-up is formalized: if an abstract group can be made into a Lie group, can it be made
into one in only one way (as a topological group which is a Lie group can)?

Encoding. A Lie group is a group `G` with a Hausdorff, second countable topology and a smooth
(`C^∞`) manifold structure without boundary, modelled on a finite-dimensional real normed space `E`
through the identity model `modelWithCornersSelf ℝ E`, such that multiplication and inversion are
smooth (Mathlib's `LieGroup`). Uniqueness of the Lie group structure carried by an abstract group is
taken up to isomorphism: whenever two Lie groups `G` and `G'` are isomorphic as abstract groups,
some abstract isomorphism between them is a diffeomorphism (smooth with smooth inverse). This is
the weakest reading of uniqueness; the literal reading (the identity map is a diffeomorphism
between any two structures on one group) implies it.

Status on MathOverflow: already answered in the comments, not in a posted answer. The first
comment, by Ryan Budney, says the structure is not unique in general: the groups R^n for n at
least one are all isomorphic as abstract groups but not as Lie groups with their standard
structures. Another comment points to a related answer on question 62385. `main` is disproved by
that counterexample with the real line and the real plane, which are isomorphic as abstract groups
but not homeomorphic.
-/

namespace OMA.S_mo_63636

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace E G] [LieGroup (modelWithCornersSelf ℝ E) ((⊤ : ℕ∞) : WithTop ℕ∞) G]
      (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
      (G' : Type) [Group G'] [TopologicalSpace G'] [T2Space G'] [SecondCountableTopology G']
      [ChartedSpace E' G'] [LieGroup (modelWithCornersSelf ℝ E') ((⊤ : ℕ∞) : WithTop ℕ∞) G'],
      Nonempty (G ≃* G') →
        ∃ e : G ≃* G',
          ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E')
            ((⊤ : ℕ∞) : WithTop ℕ∞) e ∧
          ContMDiff (modelWithCornersSelf ℝ E') (modelWithCornersSelf ℝ E)
            ((⊤ : ℕ∞) : WithTop ℕ∞) e.symm := by
  sorry

end OMA.S_mo_63636
