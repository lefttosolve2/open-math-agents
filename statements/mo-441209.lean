import Mathlib

/-!
# Hereditarily Lindelöf spaces with density continuum

Source: https://mathoverflow.net/questions/441209 (GAW, 19 February 2023)
Credit: @zhoubobby

The source: since there are L-spaces (provably in ZFC), under CH there are regular, hereditarily
Lindelöf spaces with density continuum; the asker cannot find an example without CH (under
`¬CH`), nor a proof that no such space exists under axioms like MA or PFA.

The question is whether such a space exists without extra set-theoretic hypotheses. The
statement below is the existence, in ZFC alone (Lean's ambient set theory, with no CH-type
hypothesis), of a regular hereditarily Lindelöf space whose density is the continuum `𝔠`.
A proof of it answers the question positively; if the nonexistence is consistent (for
instance under MA or PFA), this statement is unprovable.

Formalization. "Regular" is taken in the usual sense of set-theoretic topology, including
`T₁` (Mathlib's `T3Space`: regular and `T₀`, hence `T₁`). Hereditarily Lindelöf is Mathlib's
`HereditarilyLindelofSpace` (every subset is Lindelöf). The density `d(X)` is the least
cardinality of a dense subset of `X`.
-/

namespace OMA.S_mo_441209

open Cardinal

/-- The density of `X`: the least cardinality of a dense subset. -/
noncomputable def density (X : Type) [TopologicalSpace X] : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ s : Set X, Dense s ∧ #s = κ}

/-- There is a regular (`T₃`) hereditarily Lindelöf space of density `𝔠`. -/
theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X), T3Space X ∧ HereditarilyLindelofSpace X ∧
      density X = 𝔠 := by
  sorry

end OMA.S_mo_441209
