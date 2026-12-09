import Mathlib

/-!
# Restriction of Ext sheaves on closed subschemes

Source: https://mathoverflow.net/questions/320728

Let `f : X -> C` be a morphism to a smooth curve `C`. For `t : C`, let `i_t : X_t -> X` be the
inclusion of the fiber over `t`, and let `F` be a coherent sheaf on `X` that is flat over `C`.
Does there always exist an isomorphism
`i_t^* Ext^1(F, O_X) ≅ Ext^1(i_t^* F, O_{X_t})`?

We formalize the affine smooth-family case over `C = Spec(k[X])` (with `k` algebraically closed
of characteristic zero, `X = Spec(R)` a smooth affine `C`-variety, `t = a : k` a closed rational
point with fiber `X_a = Spec(R / (X - a) R)`, and `F = M~` a coherent sheaf corresponding to a
finitely generated `R`-module `M` flat over `k[X]`). Since `Ext^1` of coherent sheaves on a
Noetherian affine scheme corresponds to `Ext^1` of modules and pullback along a closed immersion
corresponds to base change `Ra ⊗[R] -`, a negative answer in this smooth affine setting refutes
the general statement.
-/

open CategoryTheory Abelian Polynomial TensorProduct

namespace OMA.S_mo_320728

/-- For every smooth affine morphism `Spec(R) -> Spec(k[X])` over an algebraically closed field
`k` of characteristic zero, every closed point `a : k` with fiber ring `Ra = R / (X - a) R`, and
every finitely generated `R`-module `M` flat over `k[X]`, the fiber pullback
`Ra ⊗[R] Ext^1_R(M, R)` is `Ra`-linearly isomorphic to `Ext^1_Ra(Ra ⊗[R] M, Ra)`. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
      (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
      [Algebra k[X] R] [Algebra.Smooth k[X] R]
      (a : k)
      (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
      [Module k[X] M] [IsScalarTower k[X] R M] [Module.Flat k[X] M],
      let Ra := R ⧸ Ideal.span {algebraMap k[X] R (Polynomial.X - Polynomial.C a)}
      Nonempty
        ((Ra ⊗[R] Ext (ModuleCat.of R M) (ModuleCat.of R R) 1) ≃ₗ[Ra]
          Ext (ModuleCat.of Ra (Ra ⊗[R] M)) (ModuleCat.of Ra Ra) 1) := by
  sorry

end OMA.S_mo_320728
