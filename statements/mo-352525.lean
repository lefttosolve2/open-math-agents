import Mathlib

/-!
# Tensor product of fields 2

Source: https://mathoverflow.net/questions/352525 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: let `K_1, K_2` be finite field extensions of a field `k`. Is it true that
`A = K_1 ⊗_k K_2` is isomorphic to a product of group algebras over fields? (A second question, on
the group-like elements of `A` in case the answer is negative, is not formalized.) The question
has no answer on the source page.

`main` states the affirmative answer; a disproof would answer no.

Formalization notes.
* A product of group algebras over fields is a finite product of rings `F_i[G_i]` with each `F_i` a
  field and each `G_i` a group (`MonoidAlgebra (F i) (G i)`). A field is the group algebra of the
  trivial group, so products of fields are included.
* Isomorphic means isomorphic as rings. The fields `F_i` are not required to contain `k`.
* No finiteness is imposed on the groups; it follows from finite dimensionality of `A` whenever
  the isomorphism is compatible with `k`.
-/

namespace OMA.S_mo_352525

open TensorProduct

/-- For finite field extensions `K₁`, `K₂` of `k`, the ring `K₁ ⊗[k] K₂` is isomorphic to a finite
product of group algebras over fields. -/
theorem main : ∀ (k K₁ K₂ : Type) [Field k] [Field K₁] [Field K₂] [Algebra k K₁] [Algebra k K₂]
    [FiniteDimensional k K₁] [FiniteDimensional k K₂],
    ∃ (n : ℕ) (F : Fin n → Type) (G : Fin n → Type) (_ : ∀ i, Field (F i)) (_ : ∀ i, Group (G i)),
      Nonempty ((K₁ ⊗[k] K₂) ≃+* ((i : Fin n) → MonoidAlgebra (F i) (G i))) := by
  sorry

end OMA.S_mo_352525
