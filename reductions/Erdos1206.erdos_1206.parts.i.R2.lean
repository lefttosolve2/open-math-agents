import FormalConjectures.ErdosProblems.«1206»

/-! Complementary reduction of Erdős Problem 1206 (part i) through the standard
additive-energy and cleaning route: control nontrivial cube-sum collisions, delete a small
hitting set in the collision graph, and transfer the resulting collision-free preimage to a
Sidon set of cubes. -/

namespace OMA.R_Erdos1206_erdos_1206_parts_i_R2

open Filter Finset

/-- Linear control of the number of nontrivial collisions among sums of two cubes. -/
def H1 : Prop :=
  ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ((((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
      fun x => x.1.1 ^ 3 + x.1.2 ^ 3 = x.2.1 ^ 3 + x.2.2 ^ 3 ∧
        ¬ ((x.1.1 = x.2.1 ∧ x.1.2 = x.2.2) ∨ (x.1.1 = x.2.2 ∧ x.1.2 = x.2.1))).card)
      ≤ K * N

/-- The finite cleaning step: linearly many collisions yield a positive-proportion
collision-free subset of `[1, N]`. -/
def H2 : Prop :=
  ∀ K N₀ : ℕ,
    (∀ N : ℕ, N₀ ≤ N →
      ((((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
        fun x => x.1.1 ^ 3 + x.1.2 ^ 3 = x.2.1 ^ 3 + x.2.2 ^ 3 ∧
          ¬ ((x.1.1 = x.2.1 ∧ x.1.2 = x.2.2) ∨ (x.1.1 = x.2.2 ∧ x.1.2 = x.2.1))).card)
        ≤ K * N) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in Filter.atTop, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c₀ ∈ A, ∀ d ∈ A,
        a ^ 3 + b ^ 3 = c₀ ^ 3 + d ^ 3 → (a = c₀ ∧ b = d) ∨ (a = d ∧ b = c₀)) ∧
      c * (N : ℝ) ≤ (A.card : ℝ)

/-- Injectivity of cubing and the cardinality bridge from a collision-free preimage to a
Sidon subset of the cubes. -/
def H3 : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ N in Filter.atTop, ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧
    (∀ a ∈ A, ∀ b ∈ A, ∀ c₀ ∈ A, ∀ d ∈ A,
      a ^ 3 + b ^ 3 = c₀ ^ 3 + d ^ 3 → (a = c₀ ∧ b = d) ∨ (a = d ∧ b = c₀)) ∧
    c * (N : ℝ) ≤ (A.card : ℝ)) →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in Filter.atTop, ∃ S : Finset ℕ,
    S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
    IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ)

theorem main : H1 → H2 → H3 → type_of% @Erdos1206.erdos_1206.parts.i := by
  intro henergy hdelete hbridge
  obtain ⟨K, N₀, henergy⟩ := henergy
  exact hbridge (hdelete K N₀ henergy)

end OMA.R_Erdos1206_erdos_1206_parts_i_R2
