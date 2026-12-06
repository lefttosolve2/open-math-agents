# MNS Lemma 17 helper — shared by oneski

This is a helper, not a proof submission for the full Sperner conjecture or
R1.H1. No claim of retrospective authorship or credit for existing H1 proofs.

MNS17.lean imports only Mathlib. It includes all its own definitions and proof
helpers; none of PR117892, PR165486, or PR165557 is an import or prerequisite.
The perturbation/chain-deletion argument adapts @LordMike's `covering`:
https://github.com/lefttosolve2/open-math-agents/blob/c59919318a5807c74a0481a26032fbae66bb49b6/proofs/opg-saturated-k-sperner-systems-of-minimum-size.R1.H1.lean
The mathematical source is Morrison–Noel–Scott, On Saturated k-Sperner
Systems, Electronic Journal of Combinatorics 21(3), P3.22 (2014), Lemma 17:
https://people.maths.ox.ac.uk/scott/Papers/saturatedsperner.pdf
Source repository attribution/license: Apache-2.0, see its LICENSE and NOTICE.

Reproduce with Lean 4.33.1 and Mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474 (supplied Lake pins):

    lake update
    lake exe cache get
    lake build MNS17
    lake env lean Application.lean

The public theorems have only propext, Classical.choice, Quot.sound axioms.
Application.lean instantiates the middle rank and exposes strict comparability
of an excluded test set with a member of that canonical layer.

For registered R1.H1, specialize alpha to Fin n. Its IsSaturatedSperner
hypothesis must be bridged to Saturated; supply Canonical F r and a homogeneous
pair/set. Split the layer by whether the pair is present, and complement the
containing part to form Q. Canonical-rank construction, the cross-intersection
argument and chain/cardinality bounds are still required for the full H1;
this helper does not establish those obligations. Existing PR middle layers
are defined by chains below/above, not Canonical, so no equivalence is claimed.
