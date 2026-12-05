import Mathlib

/-!
# Nonvanishing Tor for a submodule of a division ring

Source <https://mathoverflow.net/questions/475352>

This states the concrete existence question for nonzero `Tor₁`. The ring embeds
in a division ring through a unital ring homomorphism. Its action on the division
ring is on the left for the submodule and on the right for the first Tor argument.
A surjection from a finite free left module gives a finitely generated submodule.

Tensoring over the possibly noncommutative ring is encoded by quotienting the
integral tensor product by the span of the balancing relations. If `q` is the
free surjection, the first Tor group identifies with the kernel of the map
from the balanced tensor with `q.ker` to the balanced tensor with the free
module. A witness lies outside the balancing relations in the source and maps
into the balancing relations in the target.
-/

open scoped TensorProduct

namespace OMA.S_mo_475352

universe u

def balancingRelations {R D V : Type u} [Ring R] [DivisionRing D]
    [AddCommGroup V] [Module R V] (ι : R →+* D) : Submodule ℤ (D ⊗[ℤ] V) :=
  Submodule.span ℤ {z | ∃ (a : D) (r : R) (v : V),
    z = ((a * ι r) ⊗ₜ[ℤ] v) - (a ⊗ₜ[ℤ] (r • v))}

theorem main :
    ∃ (R D : Type u) (ringR : Ring R) (divisionD : DivisionRing D),
      letI := ringR
      letI := divisionD
      ∃ ι : R →+* D, Function.Injective ι ∧
        letI : Module R D := Module.compHom D ι
        ∃ (M : Submodule R D) (n : ℕ) (q : (Fin n → R) →ₗ[R] M),
          Function.Surjective q ∧ ∃ z : D ⊗[ℤ] q.ker,
            z ∉ balancingRelations ι ∧
            TensorProduct.map LinearMap.id (q.ker.subtype.restrictScalars ℤ) z ∈
              balancingRelations ι := by sorry

end OMA.S_mo_475352
