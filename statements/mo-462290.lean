import Mathlib

/-!
# A metabelian group with L^p compression exponents uniformly below one

Source: MathOverflow question 462290, https://mathoverflow.net/questions/462290

For a finitely generated group `G` with word metric `d` and `p ∈ [1, ∞)`, the `L^p` compression
exponent `α_p*(G)` is the supremum of the `α ≥ 0` for which there are a Lipschitz map `f` from
`G` to an `L^p` space and a constant `c > 0` with `‖f x - f y‖ ≥ c d(x, y)^α` for all `x ≠ y`;
it does not depend on the finite generating set. The question asks: is there a metabelian group
such that, for some `ε > 0` and all `p ∈ [1, ∞)`, the compression exponent in `L^p` is at most
`1 - ε`? In the known metabelian examples the exponents tend to `1` as `p → 1`: for `ℤ ≀ ℤ` it is
`max {p / (2p - 1), 2/3}` and for lamplighters over groups of polynomial growth at least
quadratic it is `max {1/p, 1/2}` (Naor–Peres), Tessera showed that polycyclic groups and the
metabelianised Baumslag–Solitar groups have exponent `1`, and Sale showed that the free
metabelian group of rank `2` has `L^p` compression `1/p` for `p ∈ [1, 2]`. Brieussel and Zheng
gave positive examples among `3`-step solvable groups. The asker believes the answer is
affirmative; `main` states that such a metabelian group exists.

Formalization. A finitely generated group is given by a type `G` with a finite generating set
`S`; `cayley S` is its Cayley graph, whose graph distance `SimpleGraph.dist` is the word metric
for `S ∪ S⁻¹`. `lpCompression S p` is the `L^p` compression exponent, where the target ranges
over all spaces `L^p(Ω, μ)` of real functions on arbitrary measure spaces and Lipschitz maps are
normalised to be `1`-Lipschitz, which does not change the exponent. Metabelian means that the
second derived subgroup is trivial. The group is required to be infinite: for a finite group the
defining set of exponents is unbounded, and the supremum would not be the compression exponent.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_462290

def cayley {G : Type} [Group G] (S : Finset G) : SimpleGraph G :=
  SimpleGraph.fromRel fun x y => ∃ s ∈ S, y = x * s

noncomputable def lpCompression {G : Type} [Group G] (S : Finset G) (p : ℝ) : ℝ :=
  sSup {α : ℝ | 0 ≤ α ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
    (f : G → MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ) (c : ℝ), 0 < c ∧
    (∀ x y, ‖f x - f y‖ ≤ ((cayley S).dist x y : ℝ)) ∧
    ∀ x y, x ≠ y → c * ((cayley S).dist x y : ℝ) ^ α ≤ ‖f x - f y‖}

theorem main :
    ∃ (G : Type) (_ : Group G) (S : Finset G), Infinite G ∧
      Subgroup.closure (S : Set G) = ⊤ ∧ derivedSeries G 2 = ⊥ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℝ, 1 ≤ p → lpCompression S p ≤ 1 - ε := by
  sorry

end OMA.S_mo_462290
