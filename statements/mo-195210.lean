import Mathlib

/-!
# Centralizers in free group algebras

Source: https://mathoverflow.net/questions/195210

**Question.** Let `A` be the group algebra of a free group and `x ∈ A`. What is the centralizer
of `x`? Is there an analogue of Bergman's theorem for free associative algebras?

Bergman (Trans. Amer. Math. Soc. 137 (1969)) proved that the centralizer of a non-scalar element
of a free associative algebra over a field `k` is isomorphic to a polynomial ring `k[t]`.
Miasnikov (arXiv:1611.03555) proved that the centralizer `C` of a non-scalar element of the free
group algebra `kF` is either isomorphic to the Laurent polynomial ring `k[t, t⁻¹]` or is the affine
coordinate ring of the complement of a `k`-point in a proper nonsingular curve `W` over `k`, and
that `W` is a line (so `C ≅ k[t]`) for the elements he calls homogeneous. He writes that he has no
example in which `W` is not a line; no later result settles it.

`main` states the Bergman-type answer: for every field `k`, every free group `F` and every
non-scalar `x ∈ kF`, the centralizer of `x` is isomorphic as a `k`-algebra to `k[t]` or to
`k[t, t⁻¹]`. A disproof is a non-scalar element whose centralizer is neither, by Miasnikov's
theorem a centralizer coming from a curve `W` other than the projective line.

Formalization. The free group on a type `α` is `FreeGroup α` and its group algebra is
`MonoidAlgebra k (FreeGroup α)`. An element is scalar when it lies in the image of
`algebraMap k`. The centralizer of `x` is Mathlib's `Subalgebra.centralizer k {x}`, the
`k`-subalgebra of elements commuting with `x`. The two model rings are `Polynomial k` and
`LaurentPolynomial k`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_195210

/-- The centralizer of a non-scalar element of a free group algebra over a field is isomorphic
to a polynomial ring or to a Laurent polynomial ring in one variable. -/
theorem main :
    ∀ (k : Type) [Field k] (α : Type) (x : MonoidAlgebra k (FreeGroup α)),
      x ∉ Set.range (algebraMap k (MonoidAlgebra k (FreeGroup α))) →
        Nonempty (Subalgebra.centralizer k {x} ≃ₐ[k] Polynomial k) ∨
          Nonempty (Subalgebra.centralizer k {x} ≃ₐ[k] LaurentPolynomial k) := by
  sorry

end OMA.S_mo_195210
