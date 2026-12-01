import FormalConjectures.ErdosProblems.«1142»

/-! Reduction R2 of Erdős Problem 1142, complementary to the structural congruence reduction R1.
H1 supplies a seed number with all shifted prime constraints, H2 is the strict
successor/amplification core, and H3 is the pure order-theoretic iteration principle producing an
infinite set. -/

namespace OMA.R_Erdos1142_erdos_1142_R2

/-- Seed core: at least one number satisfies the shifted-prime property. -/
def H1 : Prop :=
  ∃ n : ℕ, n ∈ {n | Erdos1142.Erdos1142Prop n}

/-- Amplification core: every number with the shifted-prime property has a strictly larger
successor with the same property. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∈ {n | Erdos1142.Erdos1142Prop n} →
    ∃ n' : ℕ, n' ∈ {n | Erdos1142.Erdos1142Prop n} ∧ n < n'

/-- Pure iteration principle: a seeded strictly extensible chain in this class is infinite. -/
def H3 : Prop :=
  (∃ n : ℕ, n ∈ {n | Erdos1142.Erdos1142Prop n}) →
  (∀ n : ℕ, n ∈ {n | Erdos1142.Erdos1142Prop n} →
    ∃ n' : ℕ, n' ∈ {n | Erdos1142.Erdos1142Prop n} ∧ n < n') →
  Infinite {n | Erdos1142.Erdos1142Prop n}

theorem main : H1 → H2 → H3 → type_of% @Erdos1142.erdos_1142 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos1142_erdos_1142_R2
