import OMAStatements.S_arxiv_2106_06262

-- Reduction arxiv-2106.06262.R1 of New Partition Identities From C_l^(1)-Modules
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The two conjectured coloured partition identities, separated

The pinned statement (`OMA.S_arxiv_2106_06262.main`) is the conjunction of the paper's two conjectures:

* `H1` — Conjecture 3.3, the *odd width* identity: the numerator carries one further copy of each
  residue of `D(s₀,…,sℓ)`, and the denominator one further factor at every odd `j`,
  `oddWidthIdentity k` for `2 ≤ ℓ` and `0 < ∑ i, k i`.
* `H2` — Conjecture 4.1, equation (4.7), the *even width* identity: `evenWidthIdentity k` for `1 ≤ ℓ`
  and `0 < ∑ i, k i`.

They are different identities rather than one being a corollary of the other: `H1` has width
`2 * ℓ + 1` and the extra odd denominator factor `ℓ + j % 2`, `H2` has width `2 * ℓ`, the constant
denominator multiplicity `ℓ` and no numerator shift. Their periods also differ,
`2 * ℓ + 2 * (∑ i, k i) + 2` against `2 * ℓ + 2 * (∑ i, k i) + 1`, so a proof of one does not
specialise to the other. Splitting them lets each conjecture be proved, or refuted by a single
counterexample pair `(ℓ, k)`, on its own.
-/

namespace OMA.R_arxiv_2106_06262_R1

open OMA.S_arxiv_2106_06262
open scoped BigOperators

/-- Conjecture 3.3 (odd width). -/
def H1 : Prop :=
  ∀ (ℓ : ℕ) (k : Fin (ℓ + 1) → ℕ), 2 ≤ ℓ → 0 < ∑ i, k i → oddWidthIdentity k

/-- Conjecture 4.1, equation (4.7) (even width). -/
def H2 : Prop :=
  ∀ (ℓ : ℕ) (k : Fin (ℓ + 1) → ℕ), 1 ≤ ℓ → 0 < ∑ i, k i → evenWidthIdentity k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2106_06262.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2106_06262_R1
