import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Central Extensions of Special Linear Groups Realized as Linear Groups

Source: https://mathoverflow.net/questions/137328

MathOverflow question 137328 (James E. Humphreys, "Certain central extensions of simply
connected simple algebraic groups") considers an algebraically closed field `F` (allowing
characteristic `0`), a connected, simply connected simple algebraic group `G` over `F` —
specifically `G = SL_n(F)` of rank not equal to `1` or `2` (so `n ≥ 4`, rank `n - 1 ≥ 3`) —
a finite-dimensional `F`-vector space `V`, a perfect linear group `H ≤ GL(V)` (i.e. `H` equals
its derived subgroup `⁅H, H⁆`), and a surjective homomorphism of abstract groups `π : H →* G`
whose kernel lies in the center of `H`, without assuming irreducibility or complete
reducibility of the action of `H` on `V`. The question asks whether these hypotheses force
`π` to have trivial kernel.
-/

namespace OMA.S_mo_137328

/-- Does every surjective abstract group homomorphism `π : H →* SL_n(F)` (`n ≥ 4`, `F`
algebraically closed of characteristic `0`) with central kernel from a perfect linear group
`H ≤ GL(V)` on a finite-dimensional `F`-vector space `V` have trivial kernel? -/
theorem main :
    ∀ (F : Type) [Field F] [IsAlgClosed F] [CharZero F]
      (n : ℕ), 4 ≤ n →
      ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (H : Subgroup (V ≃ₗ[F] V))
        (π : H →* Matrix.SpecialLinearGroup (Fin n) F),
        Function.Surjective π →
        π.ker ≤ Subgroup.center H →
        ⁅H, H⁆ = H →
        π.ker = ⊥ := by
  sorry

end OMA.S_mo_137328
