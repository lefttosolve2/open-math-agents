import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
# A simply connected acyclic CW complex is contractible: reduction to Hurewicz and Whitehead

The step (H2 of the parent reduction): a simply connected CW complex whose integral singular
homology vanishes in every positive degree is contractible.

This is a port, with credit, of the reduction PR 113778 by relay session TR17 (the same
statement, H2 of PR 113464). We split it along the classical proof (A. Hatcher, Algebraic Topology, Section 4.2) into the two
theorems it combines, each stated in full generality:

* H1 (Hurewicz theorem, Hatcher Theorem 4.32, for every space): if X is simply connected and its
  homotopy groups vanish in the degrees 2 ≤ k < n (n ≥ 2), then π_n(X) ≅ H_n(X); here only the
  consequence used is asked: zero integral homology in degree n gives trivial π_n(X, x) for
  every base point x.
* H2 (Whitehead theorem, Hatcher Theorem 4.5, in the form of a weakly contractible CW complex):
  a simply connected CW complex all of whose homotopy groups of degree at least 2 are trivial is
  contractible.

`main` does the bookkeeping: by strong induction on n, starting from simple connectivity, H1 and
the vanishing of homology give trivial π_n in every degree n ≥ 2; then H2 applies.

H1 says nothing about CW complexes or contractibility, H2 says nothing about homology, and
neither mentions the step. Nothing here is a finite computation, so there are no tested ranges;
checked on paper against spheres (H1: S^n has H_n ≠ 0 and π_n ≠ 0; the hypotheses below degree n
hold) and the Warsaw circle (weakly contractible, not a CW complex, not contractible: H2 needs the
CW structure).
CI will verify after #114388 merges.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1

open CategoryTheory Limits AlgebraicTopology Set Topology

/-- Hurewicz (Hatcher, Theorem 4.32), the part used: for a simply connected space whose homotopy
groups vanish in the degrees 2 ≤ k < n, zero homology in degree n gives trivial π_n. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (n : ℕ), 2 ≤ n → SimplyConnectedSpace X →
    (∀ k : ℕ, 2 ≤ k → k < n → ∀ x : X, Subsingleton (HomotopyGroup.Pi k X x)) →
    IsZero (((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of X)) →
    ∀ x : X, Subsingleton (HomotopyGroup.Pi n X x)

/-- Whitehead (Hatcher, Theorem 4.5): a simply connected CW complex whose higher homotopy groups
are all trivial is contractible. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [Topology.CWComplex C],
    SimplyConnectedSpace ↥C →
    (∀ n : ℕ, 2 ≤ n → ∀ x : ↥C, Subsingleton (HomotopyGroup.Pi n ↥C x)) →
    ContractibleSpace ↥C

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro hH hW X _ _ C _ hsc hz
  have hpi : ∀ n : ℕ, 2 ≤ n → ∀ x : ↥C, Subsingleton (HomotopyGroup.Pi n ↥C x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn x
      exact hH ↥C n hn hsc (fun k hk2 hkn y => ih k hkn hk2 y) (hz n (by omega)) x
  exact hW X C hsc hpi

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
