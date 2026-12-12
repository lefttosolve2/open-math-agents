import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Commutation preservation on the bidual of a C*-algebra

MathOverflow question 223592
https://mathoverflow.net/questions/223592/commutation-preserving-operators
Credit: @deepqntm
-/

namespace OMA.S_mo_223592

private abbrev Bidual (A : Type*) [CStarAlgebra A] := StrongDual ℂ (StrongDual ℂ A)

/-- Evaluation of the first Arens product of `F` and `G` at `φ`, given by
`F (a ↦ G (b ↦ φ (a * b)))`. Both Arens products agree for C*-algebras. -/
private noncomputable def arensPairing {A : Type*} [CStarAlgebra A]
    (F G : Bidual A) (φ : StrongDual ℂ A) : ℂ :=
  let leftValues := (ContinuousLinearMap.compL ℂ A A ℂ φ).comp (ContinuousLinearMap.mul ℂ A)
  F (G.comp leftValues)

/-- The double transpose, defined by precomposing each tested functional with `T`. -/
private noncomputable def bidualMap {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (T : A →L[ℂ] B) (F : Bidual A) : Bidual B :=
  F.comp ((ContinuousLinearMap.compL ℂ A B ℂ).flip T)

/-- For unital complex C*-algebras, does a bounded linear bijection that
preserves commuting pairs have a double transpose with the same property?
Commutation in a bidual is tested by evaluation on every dual functional. -/
theorem main :
    ∀ (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] (T : A →L[ℂ] B),
      Function.Bijective T →
      (∀ a b : A, Commute a b → Commute (T a) (T b)) →
      ∀ F G : Bidual A, (∀ φ : StrongDual ℂ A, arensPairing F G φ = arensPairing G F φ) →
        ∀ ψ : StrongDual ℂ B,
          arensPairing (bidualMap T F) (bidualMap T G) ψ =
            arensPairing (bidualMap T G) (bidualMap T F) ψ := by
  sorry

end OMA.S_mo_223592
