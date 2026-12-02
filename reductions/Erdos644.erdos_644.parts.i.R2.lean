import FormalConjectures.ErdosProblems.«644»

/-! A two-sided quantitative reduction of Erdős Problem 644(i).  H1 is the asymptotic upper
bound for 7-wise locally 2-coverable families; H2 is the matching lower-bound construction;
H3 is the real-analytic squeeze converting the two one-sided bounds into the claimed asymptotic.
This is complementary to the finite-error hypergraph reduction R1. -/

namespace OMA.R_Erdos644_erdos_644_parts_i_R2

open Filter Asymptotics

/-- Upper-bound core: the transversal ratio is eventually at most `3 / 4 + ε` for every
positive error. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) ≤
      ((3 / 4 : ℝ) + ε) * k

/-- Lower-bound core: matching constructions force the transversal ratio to be eventually at
least `3 / 4 - ε` for every positive error. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ((3 / 4 : ℝ) - ε) * k ≤
      ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ)

/-- Real-analytic squeeze: the matching one-sided ratio bounds imply asymptotic equivalence to
`(3 / 4) k`. -/
def H3 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) ≤
      ((3 / 4 : ℝ) + ε) * k) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ((3 / 4 : ℝ) - ε) * k ≤
      ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ)) →
  (fun k ↦ ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ)) ~[atTop]
    (fun k ↦ (3 / 4 : ℝ) * k)

theorem main : H1 → H2 → H3 → type_of% @Erdos644.erdos_644.parts.i := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos644_erdos_644_parts_i_R2
