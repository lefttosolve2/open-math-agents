import Mathlib

/-!
# Deformation of a Hopf algebra

Source: https://mathoverflow.net/questions/237194
Credit: @xor2k

The question (MathOverflow 237194) reads, with its four pictures replaced by [image]:
  A deformation of a Hopf algebra is defined as follows. [image]
  On page 171 of the book a guide to quantum groups, Remark 2, it is said that Any deformation
  of a Hopf algebra $A$ as a bialgebra is automatically a Hopf algebra.
  Now we consider a deformation (mod $h^{n+1}$) of a Hopf algebra $A$. It is defined on page 172
  of the book: a guide to quantum groups. [image] [image]
  My question is: is a deformation (mod $h^{n+1}$) of a Hopf algebra $A$ as a bialgebra also
  automatically a Hopf algebra? Thank you very much.

What is stated: the answer YES to the last sentence. `main` says: let k be a field, n a natural
number, R = k[h]/(h^(n+1)), A a Hopf algebra over k and B a bialgebra over R that is a deformation
(mod h^(n+1)) of A as a bialgebra. Then the bialgebra B has an antipode, that is, the given
bialgebra structure of B extends to a Hopf algebra structure over R.

IMPORTANT, the definition was NOT taken from the post. The post gives the definition of a
deformation and of a deformation (mod h^(n+1)) only as pictures of pages 171 and 172 of Chari and
Pressley, A Guide to Quantum Groups, and the pictures were not available when this statement was
written. The definition used here is the one of that book as recalled from memory (Definition
6.1.1 and the remarks after it), not checked against the pictures:
  a deformation of a Hopf algebra A over a field k is a topological Hopf algebra A_h over k[[h]]
  such that (i) A_h is isomorphic to A[[h]] as a k[[h]]-module and (ii) the product and the
  coproduct of A_h are congruent to those of A modulo h; a deformation (mod h^(n+1)) is defined in
  the same way with k[[h]] replaced by k[h]/(h^(n+1)) (so A[[h]] becomes A tensor k[h]/(h^(n+1))
  and no topology is needed); a deformation as a bialgebra is the same with the word Hopf algebra
  replaced by bialgebra for A_h, so that no antipode of A_h is given.

How the definition is encoded. B is any ring with a structure of bialgebra over R (Mathlib
`Bialgebra`), and the two conditions are the two hypotheses of `main`:
  (i)  there is an isomorphism of R-modules from B to R ⊗[k] A (R acting on the left factor);
  (ii) the reduction of B modulo h is A as a bialgebra: there is an isomorphism of k-bialgebras
       (Mathlib `BialgEquiv`) from k ⊗[R] B to A. Here k is an R-algebra through the map
       `modH` that sends h to 0 (the instance `modHAlgebra`), so k ⊗[R] B is B / hB, and it
       carries the base change bialgebra structure of Mathlib (`TensorProduct.instBialgebra`):
       product, unit, coproduct and counit of B taken modulo h.
A deformation in the sense recalled above satisfies both: (i) is its condition (i), and the module
isomorphism of (i) taken modulo h is a k-linear bijection from B / hB to A that respects products
and coproducts by condition (ii), hence also units and counits, because the unit of a product and
the counit of a coproduct are unique. The hypotheses of `main` do not ask that the isomorphisms of
(i) and (ii) be compatible, so `main` has the weaker hypotheses (it is in fact equivalent, since B
is free and h is nilpotent, but this is not needed).

Other reading choices:
* Hopf algebra means Mathlib `HopfAlgebra`: a bialgebra with a linear map S (the antipode) such
  that mult (S ⊗ id) comult = unit counit = mult (id ⊗ S) comult. Bijectivity of the antipode is
  neither assumed for A nor claimed for B.
* The conclusion `∃ H : HopfAlgebra R B, H.toBialgebra = bi` says that the GIVEN bialgebra
  structure `bi` of B is the bialgebra structure of a Hopf algebra structure; a Hopf algebra
  structure with some other product or coproduct would not do.
* k[h]/(h^(n+1)) is the quotient of the polynomial ring `k[X]` by the ideal spanned by X^(n+1);
  all n ≥ 0 are covered (for n = 0 the ring is k).
* A and B are rings (`Ring`), which is no restriction for algebras over a field or over R.
* Only the question about deformations (mod h^(n+1)) is stated. The remark of the book about
  deformations over k[[h]] is quoted by the asker as known and is not stated.

Where it is settled: the page has one answer (score 2, not accepted) that answers yes. It
shows by a successive approximation modulo h, h^2, ... that an element of a deformed algebra
whose reduction modulo h is invertible is invertible, and applies this to the identity map in
the deformed convolution algebra of linear maps, whose inverse is the antipode. The answer writes
the deformation in the form A[h]/h^(n+1) with deformed structure maps, which agrees with the
definition used here. The data are from the public dump of April 2024; later answers and edits
were not seen.
-/

namespace OMA.S_mo_237194

open Polynomial TensorProduct

universe u v w

/-- The ring `k[h]/(h^(n+1))`, as the quotient of `k[X]` by the ideal spanned by `X^(n+1)`. -/
abbrev TruncRing (k : Type u) [Field k] (n : ℕ) : Type u :=
  k[X] ⧸ Ideal.span {(X : k[X]) ^ (n + 1)}

/-- Reduction modulo `h`: the map of `k`-algebras from `k[h]/(h^(n+1))` to `k` that sends the
class of a polynomial `p` to `p(0)`, so `h` goes to `0`. -/
noncomputable def modH (k : Type u) [Field k] (n : ℕ) : TruncRing k n →ₐ[k] k :=
  Ideal.Quotient.liftₐ (Ideal.span {(X : k[X]) ^ (n + 1)}) (Polynomial.aeval (0 : k))
    (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      simp)

/-- `k` as an algebra over `k[h]/(h^(n+1))` through reduction modulo `h`. With this structure
`k ⊗[TruncRing k n] B` is the reduction `B / hB` of a module `B` over `k[h]/(h^(n+1))`. -/
noncomputable instance modHAlgebra (k : Type u) [Field k] (n : ℕ) : Algebra (TruncRing k n) k :=
  (modH k n).toRingHom.toAlgebra

/-- A deformation (mod `h^(n+1)`) of a Hopf algebra `A` as a bialgebra is a Hopf algebra: if `B`
is a bialgebra over `R = k[h]/(h^(n+1))`, isomorphic to `R ⊗[k] A` as an `R`-module, whose
reduction modulo `h` is isomorphic to `A` as a bialgebra over `k`, then the bialgebra structure of
`B` is that of a Hopf algebra over `R`. -/
theorem main : ∀ (k : Type u) [Field k] (n : ℕ) (A : Type v) [Ring A] [HopfAlgebra k A]
    (B : Type w) [Ring B] [bi : Bialgebra (TruncRing k n) B],
    Nonempty (B ≃ₗ[TruncRing k n] TruncRing k n ⊗[k] A) →
    Nonempty (k ⊗[TruncRing k n] B ≃ₐc[k] A) →
    ∃ H : HopfAlgebra (TruncRing k n) B, H.toBialgebra = bi := by
  sorry

end OMA.S_mo_237194
