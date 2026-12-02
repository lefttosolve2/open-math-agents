import Mathlib

/-!
# Is every irreducible representation of $Sp(m)$ a representation of $U(2m)$? (first question)

Source: https://mathoverflow.net/questions/455888
Credit: @isaiahadams7

The post asks:
'If $Sp(m)$ is the group of linear automorphisms of $\mathbb{C}^{2m}$ which fix a complex symplectic form $\omega$ and a quaternionic structure $j$ on $\mathbb{C}^{2m}$, then it is clear that $Sp(m)$ is a subgroup of $U(2m)$ (indeed $\omega(j-,-)$ is a hermitian inner product on $\mathbb{C}^{2m}$). If $V$ is a complex irreducible representation of $Sp(m)$, is $V$ also a representation of $U(2m)$, such that when you restrict the action to $Sp(m)$, you recover the original one?'

`main` states the negative answer: there are `m`, `n` and a continuous irreducible representation of `Sp(m)` on
`ℂ^n` which is not the restriction of any continuous representation of `U(2m)` on `ℂ^n`. The follow-up question
of the post (a generalization to arbitrary compact semisimple Lie groups, asked only under the assumption of a
positive answer) and the question in the linked Math.SE post are NOT covered.

Reading choices:
* `ℂ^{2m}` is indexed by `Fin m ⊕ Fin m`, the symplectic form is the standard one with matrix `Matrix.J (Fin m) ℂ`,
  and the hermitian inner product `ω(j-,-)` is the standard one. So `U(2m)` is `Matrix.unitaryGroup (Fin m ⊕ Fin m) ℂ`
  and `Sp(m)` is the set of unitary matrices which lie in Mathlib's `Matrix.symplecticGroup (Fin m) ℂ`
  (a unitary matrix fixes the standard quaternionic structure exactly when it fixes the standard symplectic form).
  Every compatible pair `(ω, j)` is conjugate to the standard one, so nothing is lost.
* `Sp m` is written as a `Submonoid` of the matrix monoid (the infimum of two Mathlib submonoids); it is closed
  under inverses, so it is the group `Sp(m)`, and a monoid homomorphism out of it is a group homomorphism.
* A complex representation is finite dimensional and continuous, as usual for Lie groups. It is encoded as a
  continuous monoid homomorphism into the `n × n` complex matrices, for an arbitrary natural number `n` (the image
  of a group automatically consists of invertible matrices, so this is a homomorphism to `GL_n(ℂ)`).
* Irreducible means `n` is positive and the only subspaces of `ℂ^n` invariant under all `ρ g` are `⊥` and `⊤`.
* 'V is also a representation of U(2m) such that the restriction recovers the original one' is read as: there is
  a continuous representation of `U(2m)` on the same space `ℂ^n` whose value at every element of `Sp(m)` equals
  the original matrix.
* The answer is read as no: `main` is the existence of a continuous irreducible representation of some `Sp(m)`
  with no such extension.

Disclosure: there are no answers on the page. In the comments, Dan Petersen says the claim is not true, and
testaccount gives the family of counterexamples used here in the case `m = 2`: for `V = ℂ^{2m}`, the
codimension one `Sp(m)`-submodule `W` of the second exterior power of `V` is irreducible for `Sp(m)` and is not
a representation of `U(2m)`. The asker (in the edit and a comment) and David E Speyer confirm that these are
counterexamples for each `m > 1`. No detailed proof is on the page.
-/

open Matrix

namespace OMA.S_mo_455888

/-- The compact symplectic group `Sp(m)`: the unitary `2m × 2m` complex matrices (indexed by `Fin m ⊕ Fin m`)
which preserve the standard complex symplectic form, as a submonoid of the matrix monoid. -/
def Sp (m : ℕ) : Submonoid (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) :=
  Matrix.symplecticGroup (Fin m) ℂ ⊓ Matrix.unitaryGroup (Fin m ⊕ Fin m) ℂ

/-- A matrix representation `ρ` of a monoid `G` on `ℂ^n` is irreducible: the space is nonzero and the only
subspaces invariant under every `ρ g` are the zero subspace and the whole space. -/
def IsIrreducibleRep {G : Type} [Monoid G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ) : Prop :=
  0 < n ∧ ∀ p : Submodule ℂ (Fin n → ℂ),
    (∀ g : G, ∀ v ∈ p, (ρ g).mulVec v ∈ p) → p = ⊥ ∨ p = ⊤

/-- There are `m`, `n` and a continuous irreducible representation `ρ` of `Sp(m)` on `ℂ^n` such that no
continuous representation of `U(2m)` on `ℂ^n` restricts to `ρ` on `Sp(m)`. -/
theorem main :
    ∃ (m n : ℕ) (ρ : ↥(Sp m) →* Matrix (Fin n) (Fin n) ℂ),
      Continuous ρ ∧ IsIrreducibleRep ρ ∧
      ¬ ∃ ρ' : ↥(Matrix.unitaryGroup (Fin m ⊕ Fin m) ℂ) →* Matrix (Fin n) (Fin n) ℂ,
        Continuous ρ' ∧ ∀ g : ↥(Sp m), ρ' ⟨g.1, g.2.2⟩ = ρ g := by
  sorry

end OMA.S_mo_455888
