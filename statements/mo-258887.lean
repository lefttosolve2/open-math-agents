import Mathlib

/-!
# Minimum product of degrees of generators of a finite separable extension

Source: https://mathoverflow.net/questions/258887
Credit: @jaredwilder

READING CHOICES:
- The question fixes a finite field extension E/K and asks about the minimum
  of products of individual extension degrees over all finite generating sets.
- We formalize the explicit assertion in the question that equality holds for
  finite separable extensions, with universal fields K,E.
- A finite generating family is a Finset of E whose intermediate field adjoin is top.
- The product of individual generator degrees is taken in ℕ using Module.finrank
  over the intermediate field K⟮x⟯.
- The minimum over possible finite generator sets is Nat.sInf of their costs.
- Repetitions do not improve the minimum, so a Finset suffices.
- Separability is expressed as Algebra.IsSeparable K E and finite extension
  as FiniteDimensional K E.
- The purely inseparable counterexample described in the source is not asserted
  to be formalized by this theorem.
-/

namespace OMA.S_mo_258887

universe u v

noncomputable def generatorCost (K : Type u) (E : Type v)
    [Field K] [Field E] [Algebra K E] (s : Finset E) : ℕ :=
  ∏ x ∈ s, Module.finrank K (↥(IntermediateField.adjoin K ({x} : Set E)))

noncomputable def minimumGeneratorCost (K : Type u) (E : Type v)
    [Field K] [Field E] [Algebra K E] : ℕ :=
  sInf {d : ℕ | ∃ s : Finset E,
    IntermediateField.adjoin K (s : Set E) = ⊤ ∧ d = generatorCost K E s}

theorem main :
    ∀ (K : Type u) (E : Type v)
      [Field K] [Field E] [Algebra K E]
      [FiniteDimensional K E] [Algebra.IsSeparable K E],
      minimumGeneratorCost K E = Module.finrank K E := by
  sorry

end OMA.S_mo_258887
