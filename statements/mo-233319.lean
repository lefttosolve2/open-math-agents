import Mathlib

/-!
# One more strengthening of Frankl's conjecture

Source: https://mathoverflow.net/questions/233319
-- Credit: @max-otc

For `c ≥ 1` and `k ≥ 0`, let `s(c,k)` be the least natural number `s` such that every
union-closed family with at least `s` members of cardinality `≥ k` has at least `c` members
whose intersection has cardinality `≥ k`. The asker conjectures that for every `c ≥ 1` there
is a polynomial `f_c` with `s(c,k) = f_c(k)` for every natural number `k`. The comments and
answers cast doubt on this conjecture, and the asker later says it has no value.

Conventions: a family is a `Finset (Finset ℕ)` (any finite union-closed family embeds in
this setting). It is union-closed if `A ∪ B ∈ F` for all `A, B ∈ F`. "At least `c` members
whose intersection has cardinality `≥ k`" means there is a subfamily `G ⊆ F` with at least
`c` members and a set `T` with `k ≤ |T|` that is contained in every member of `G`, i.e. the
common intersection of `G` has at least `k` elements. `s(c,k)` is `sInf` of the set of
valid `s`. The polynomial is taken over `ℚ`, since `f_5 = (X^2 + 5X)/2 + 5` has rational
coefficients.
-/

namespace OMA.S_mo_233319

/-- `F` is union-closed. -/
def UnionClosed (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- Property: every union-closed family with at least `s` members of cardinality `≥ k`
has at least `c` members whose common intersection has cardinality `≥ k`. -/
def Good (c k s : ℕ) : Prop :=
  ∀ F : Finset (Finset ℕ), UnionClosed F →
    s ≤ (F.filter (fun A => k ≤ A.card)).card →
    ∃ G : Finset (Finset ℕ), G ⊆ F ∧ c ≤ G.card ∧
      ∃ T : Finset ℕ, k ≤ T.card ∧ ∀ A ∈ G, T ⊆ A

/-- `s(c,k)`: the least `s` with `Good c k s`. -/
noncomputable def sfun (c k : ℕ) : ℕ := sInf {s : ℕ | Good c k s}

theorem main : ∀ c : ℕ, 1 ≤ c →
    ∃ f : Polynomial ℚ, ∀ k : ℕ, (sfun c k : ℚ) = f.eval (k : ℚ) := by
  sorry

end OMA.S_mo_233319
