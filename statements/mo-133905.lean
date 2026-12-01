import Mathlib

/-!
# MathOverflow 133905: classification of rank 2 Z/p^nZ-algebras with invertible discriminant

Source: https://mathoverflow.net/questions/133905
Credit: @YevhenDiachenko0

Serre's remark (Lectures on the Mordell-Weil theorem, appendix): an algebra `A` over
`Z/p^n Z` which is free of rank `2` and has invertible discriminant is completely determined
(up to isomorphism) by whether `A/pA ≅ F_p × F_p` or `A/pA ≅ F_{p^2}`. The title says
invertible discriminant (the body's `non invertible` is a typo: the body itself uses that
`A/pA` is reduced). The statement has two parts: (1) for every such `A`, the reduction
`A/pA` is isomorphic to `ZMod p × ZMod p` or to `GaloisField p 2`; (2) two such algebras
`A`, `B` are isomorphic as `Z/p^n`-algebras if and only if `A/pA` and `B/pB` are isomorphic
rings. Conventions: `p` prime, `n ≥ 1`; the algebras are commutative rings (automatic in
rank 2, and needed for `Algebra.discr`); free of rank 2 with invertible discriminant means
some basis indexed by `Fin 2` has unit discriminant `Algebra.discr` (the determinant of the
trace form; invertibility does not depend on the basis).
-/

namespace OMA.S_mo_133905

/-- `A` is a free `R`-module of rank `2` with invertible discriminant: some basis indexed by
`Fin 2` has unit discriminant. -/
def IsRankTwoUnitDiscr (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Prop :=
  ∃ b : Module.Basis (Fin 2) R A, IsUnit (Algebra.discr R ⇑b)

theorem main : ∀ (p n : ℕ) [Fact p.Prime], 1 ≤ n →
    (∀ (A : Type) [CommRing A] [Algebra (ZMod (p ^ n)) A],
      IsRankTwoUnitDiscr (ZMod (p ^ n)) A →
        Nonempty ((A ⧸ Ideal.span {(p : A)}) ≃+* ZMod p × ZMod p) ∨
          Nonempty ((A ⧸ Ideal.span {(p : A)}) ≃+* GaloisField p 2)) ∧
    (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra (ZMod (p ^ n)) A]
      [Algebra (ZMod (p ^ n)) B],
      IsRankTwoUnitDiscr (ZMod (p ^ n)) A → IsRankTwoUnitDiscr (ZMod (p ^ n)) B →
      (Nonempty (A ≃ₐ[ZMod (p ^ n)] B) ↔
        Nonempty ((A ⧸ Ideal.span {(p : A)}) ≃+* (B ⧸ Ideal.span {(p : B)})))) := by
  sorry

end OMA.S_mo_133905
