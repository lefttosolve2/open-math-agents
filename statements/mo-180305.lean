import Mathlib

/-!
# Element in spin group

Source: https://mathoverflow.net/questions/180305
Credit: @marcomarchesi

Let $V$ be a real vector space equipped with a positive-definite quadratic form $g$ (so the
Clifford algebra $Cl(V, g)$ satisfies $xy + yx = 2g(x, y)$ for $x, y \in V$, and the
canonical anti-involution `CliffordAlgebra.reverse` satisfies $x^* = x$ for $x \in V$).
For even elements $u \in Cl^0(V, g)$, Mathlib's Clifford conjugation `star` agrees with
`CliffordAlgebra.reverse`, so `u ∈ unitary (CliffordAlgebra Q)` matches $u^* u = u u^* = 1$.

If $u \in Cl(V, g)$ is unitary, even, and conjugation $\varphi(u)(x) = u x u^{-1}$ maps $V$
into $V$ as an element of $SO(V, g)$, is $u \in \mathrm{Spin}(V)$?

Note on dimensions: as is standard for $SO(V, g)$ and $\mathrm{Spin}(V)$ in this context,
we assume `[FiniteDimensional ℝ V]` (so $\det$ is well-defined) and `[Nontrivial V]`
(avoiding the degenerate $0$-dimensional case where $-1$ acts trivially on $V = \{0\}$
while no unit vectors exist in $V$).
-/

namespace OMA.S_mo_180305

theorem main :
    ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
      (Q : QuadraticForm ℝ V), Q.PosDef →
      ∀ u : (CliffordAlgebra Q)ˣ,
        (u : CliffordAlgebra Q) ∈ unitary (CliffordAlgebra Q) →
        (u : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q →
        (∃ φ : Q.IsometryEquiv Q,
          (φ.toLinearEquiv : V →ₗ[ℝ] V).det = 1 ∧
          ∀ x : V,
            (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q x * (↑(u⁻¹) : CliffordAlgebra Q) =
              CliffordAlgebra.ι Q (φ x)) →
        (u : CliffordAlgebra Q) ∈ spinGroup Q := by
  sorry

end OMA.S_mo_180305
