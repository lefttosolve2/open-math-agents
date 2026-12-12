import Mathlib

/-!
# Structure of residually soluble groups with nilpotent quotients

Source: https://mathoverflow.net/questions/509215
The author's reply to YCor allows any finitely generated solvable group as the complement.
-/

namespace OMA.S_mo_509215

/-- Every term of the derived series has finite index in the group itself. -/
def finiteIndexDerivedSeries (K : Type*) [Group K] : Prop :=
  ∀ n : ℕ, (derivedSeries K n).FiniteIndex

/-- The quotient splits as an internal semidirect product. Normality of the
first factor and unique factorization give the action by conjugation. -/
def hasRequestedSplitting (V : Type*) [Group V] : Prop :=
  ∃ A B : Subgroup V, A.Normal ∧ A.IsComplement' B ∧
    Infinite A ∧ finiteIndexDerivedSeries A ∧ Group.FG B ∧ IsSolvable B

/-- Residual solubility says that the intersection of the finite derived series is trivial. -/
theorem main :
    ∀ (G : Type*) [Group G] [Group.FG G] [Group.ResiduallyFinite G],
    (⨅ n : ℕ, derivedSeries G n) = ⊥ →
    ∀ (K : Subgroup G) [K.Normal] [Infinite K], finiteIndexDerivedSeries K →
    (∀ q : G ⧸ K, IsOfFinOrder q → q = 1) → Group.IsNilpotent (G ⧸ K) →
    ∃ U : Subgroup G, U.FiniteIndex ∧
      ∃ N : Subgroup U, ∃ _ : N.Normal, hasRequestedSplitting (U ⧸ N) := by
  sorry

end OMA.S_mo_509215
