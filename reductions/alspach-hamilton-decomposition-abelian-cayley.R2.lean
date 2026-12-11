import OMAStatements.S_alspach_hamilton_decomposition_abelian_cayley

-- Reduction alspach-hamilton-decomposition-abelian-cayley.R2 of Alspach's conjecture: Hamilton decompositions of Cayley graphs of abelian groups
-- Credit: @zxcipo753

/-!
# Hamilton decompositions of abelian Cayley graphs: separate valency six from other even valencies

Splits `alspach-hamilton-decomposition-abelian-cayley` (`S.card = 2 * k`, `1 ≤ k`) at `k = 3`:

* `H1`: connected six-regular Cayley graphs of finite abelian groups (`S.card = 6`).
* `H2`: connected `2k`-regular Cayley graphs of finite abelian groups with `1 ≤ k` and `k ≠ 3`.
-/

namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R2

open OMA.S_alspach_hamilton_decomposition_abelian_cayley

/-- Hamilton decomposition of connected six-regular abelian Cayley graphs. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
    (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = 6 →
      (cayley S).Connected →
        ∃ (u : Fin 3 → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
          (∀ i, (c i).IsHamiltonianCycle) ∧
          (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
          (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

/-- Hamilton decomposition of connected `2k`-regular abelian Cayley graphs for `k ≠ 3`. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    1 ≤ k → k ≠ 3 → (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = 2 * k →
      (cayley S).Connected →
        ∃ (u : Fin k → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
          (∀ i, (c i).IsHamiltonianCycle) ∧
          (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
          (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

theorem main : H1 → H2 → type_of% @OMA.S_alspach_hamilton_decomposition_abelian_cayley.main := by
  intro h1 h2 A _ _ _ S k hk h0 hneg hcard hconn
  by_cases hk3 : k = 3
  · subst hk3
    exact h1 A S h0 hneg hcard hconn
  · exact h2 A S k hk hk3 h0 hneg hcard hconn

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R2
