import Mathlib

/-!
# Freeness of the right kernel of a differential operator matrix

Source https://mathoverflow.net/questions/235414 (Peter Kravchuk).

The question asks for general criteria on a right-linear map and mentions
access to a possibly redundant family generating its kernel. No specific
matrix is given. These tests work over arbitrary associative unital rings,
including the ring of differential operators with rational coefficients.
Right A-modules are written as left modules over the opposite ring. The
free module of rank k is represented by k copies of that opposite ring.

The characterization with generators takes T with image ker φ and S
generating the relations among the columns of T. It asks for three finite
matrix identities. A second test works directly with a generalized inverse
of φ. A third, sufficient condition uses a choice of pivot columns after
a change of basis and requires no generalized inverse.

Lozio
-/

namespace OMA.S_mo_235414

universe u

abbrev Col (A : Type u) (k : ℕ) := Fin k → Aᵐᵒᵖ

/-- Freeness with the prescribed number of basis vectors. -/
def FreeKernel {A : Type u} [Ring A] {k l : ℕ}
    (φ : Col A k →ₗ[Aᵐᵒᵖ] Col A l) (r : ℕ) : Prop :=
  Nonempty (Col A r ≃ₗ[Aᵐᵒᵖ] LinearMap.ker φ)

theorem main :
    ∀ (A : Type u) [Ring A] (k l r : ℕ) (φ : Col A k →ₗ[Aᵐᵒᵖ] Col A l),
      (∀ (d m : ℕ) (T : Col A d →ₗ[Aᵐᵒᵖ] Col A k) (S : Col A m →ₗ[Aᵐᵒᵖ] Col A d),
        LinearMap.range T = LinearMap.ker φ → LinearMap.range S = LinearMap.ker T →
        (FreeKernel φ r ↔
          ∃ (U : Col A r →ₗ[Aᵐᵒᵖ] Col A d) (V : Col A d →ₗ[Aᵐᵒᵖ] Col A r)
            (W : Col A d →ₗ[Aᵐᵒᵖ] Col A m),
            V.comp U = LinearMap.id ∧ V.comp S = 0 ∧
              U.comp V + S.comp W = LinearMap.id)) ∧
      (∀ g : Col A l →ₗ[Aᵐᵒᵖ] Col A k, φ.comp (g.comp φ) = φ →
        (FreeKernel φ r ↔
          ∃ (U : Col A r →ₗ[Aᵐᵒᵖ] Col A k) (V : Col A k →ₗ[Aᵐᵒᵖ] Col A r),
            V.comp U = LinearMap.id ∧ U.comp V = (LinearMap.id : Module.End Aᵐᵒᵖ (Col A k)) - g.comp φ)) ∧
      (∀ (p : ℕ) (e : (Col A p × Col A r) ≃ₗ[Aᵐᵒᵖ] Col A k),
        Function.Injective (fun y => φ (e (y,0))) →
        Set.range (fun z => φ (e (0,z))) ⊆ Set.range (fun y => φ (e (y,0))) →
        FreeKernel φ r) := by
  sorry

end OMA.S_mo_235414
