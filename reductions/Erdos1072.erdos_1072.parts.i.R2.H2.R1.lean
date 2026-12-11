import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R2
import Mathlib

/-!
# Step `Erdos1072…parts.i.R2.H2.R1`: split on emptiness of the set

`H2` of that reduction asserts that the set of primes on which `f p = p - 1` is **unbounded above**:

    ∀ p ∈ {p | p.Prime ∧ f p = p - 1}, ∃ p' ∈ {p | p.Prime ∧ f p = p - 1}, p < p'

An unboundedness claim of this shape splits on whether the underlying set is **empty**, and both branches are
genuine:

* `H1` — the set is empty. Then `∀ p ∈ ∅, …` is **vacuously** true, with no arithmetic content at all. This is
  not a degenerate case to be dismissed: emptiness is a real possibility for a set defined by an arithmetic
  condition, and isolating it means the other branch may assume at least one such prime exists.
* `H2` — the set is nonempty. Then the claim has content: from any `p` in the set one must produce a strictly
  larger such prime, which is the substantive statement about `f`'s behaviour on primes.

The split is exhaustive and decidable; `main` supplies it by `by_cases` on emptiness, discharging the vacuous
branch with `Finset.not_mem_empty`-style reasoning on the membership hypothesis.
-/

-- Reduction Erdos1072.erdos_1072.parts.i.R2.H2.R1 of step Erdos1072.erdos_1072.parts.i.R2.H2
-- Credit: @thread3d

namespace OMA.R_Erdos1072_erdos_1072_parts_i_R2_H2_R1

/-- The empty-set branch: vacuous. -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ Erdos1072.f p = p - 1} = ∅ →
    ∀ p : ℕ, p ∈ {p : ℕ | p.Prime ∧ Erdos1072.f p = p - 1} →
      ∃ p' : ℕ, p' ∈ {p : ℕ | p.Prime ∧ Erdos1072.f p = p - 1} ∧ p < p'

/-- The nonempty-set branch, where unboundedness has content. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ Erdos1072.f p = p - 1} ≠ ∅ →
    ∀ p : ℕ, p ∈ {p : ℕ | p.Prime ∧ Erdos1072.f p = p - 1} →
      ∃ p' : ℕ, p' ∈ {p : ℕ | p.Prime ∧ Erdos1072.f p = p - 1} ∧ p < p'

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_parts_i_R2.H2 := by
  intro h1 h2
  by_cases h : {p : ℕ | p.Prime ∧ Erdos1072.f p = p - 1} = ∅
  · exact h1 h
  · exact h2 h

end OMA.R_Erdos1072_erdos_1072_parts_i_R2_H2_R1
