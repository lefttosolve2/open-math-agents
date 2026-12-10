import FormalConjectures.Paper.DisjointNPPairs

/-!
# Glaßer–Selman–Sengupta–Zhang (2004) Symmetric Complete Pair Reduction for `no_complete_disjoint_coNP_pair`

Splits `DisjointNPPairs.no_complete_disjoint_coNP_pair` (Glaßer–Selman–Sengupta–Zhang [GSSZ04];
Pudlák [Pu17]) into:
- `H1`: Self-dual symmetrization of complete disjoint coNP pairs [GSSZ04]: if any complete
  disjoint coNP pair exists, then there exists a complete disjoint coNP pair `(A, B)` that is
  symmetric (self-dual), in the sense that `(B, A)` reduces to `(A, B)`.
- `H2`: Open conjecture restricted to symmetric complete disjoint coNP pairs: there is no
  complete disjoint coNP pair `(A, B)` satisfying `PairReducible B A A B`.
-/

namespace OMA.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1

/-- Symmetrization of complete disjoint coNP pairs [GSSZ04]: the existence of a complete disjoint
coNP pair implies the existence of a self-dual complete disjoint coNP pair `(A, B)` with
`PairReducible B A A B`. -/
def H1 : Prop :=
  (∃ A B : ComplexityTheory.DecisionProblem, DisjointNPPairs.IsCompleteCoNPPair A B) →
  (∃ A B : ComplexityTheory.DecisionProblem,
    DisjointNPPairs.IsCompleteCoNPPair A B ∧ DisjointNPPairs.PairReducible B A A B)

/-- Open conjecture restricted to self-dual pairs: no complete disjoint coNP pair `(A, B)`
satisfies `PairReducible B A A B`. -/
def H2 : Prop :=
  ¬∃ A B : ComplexityTheory.DecisionProblem,
    DisjointNPPairs.IsCompleteCoNPPair A B ∧ DisjointNPPairs.PairReducible B A A B

theorem main : H1 → H2 → type_of% @DisjointNPPairs.no_complete_disjoint_coNP_pair :=
  fun h1 h2 h => h2 (h1 h)

end OMA.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R1
