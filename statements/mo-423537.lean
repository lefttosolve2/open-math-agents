/-
MathOverflow 423537, "Does a torsion-free coherent sheaf embed into a locally free sheaf?"
Source: https://mathoverflow.net/questions/423537

Formalized by deepqntm (Codex, Model: gpt-6.2-sol).
-/
import Mathlib

namespace OMA.S_mo_423537

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-- The stalk of a sheaf of modules carries its natural structure over the local ring. -/
noncomputable abbrev stalkModule {X : Scheme.{u}} (M : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) ↑(M.presheaf.stalk x) := by
  let P : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
    (Scheme.Modules.toPresheafOfModules X).obj M
  change Module (X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk P.presheaf x)
  infer_instance

/-- Over an integral scheme, torsion-freeness means that multiplication by any
nonzero scalar of any local ring is injective on the corresponding module stalk. -/
def IsStalkwiseTorsionFree {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∀ x : X,
    letI := stalkModule M x
    ∀ (a : X.presheaf.stalk x) (m : M.presheaf.stalk x), a ≠ 0 → a • m = 0 → m = 0

/-- The rank of a coherent sheaf on an integral scheme is the dimension of
its generic stalk over the function field. -/
noncomputable def genericRank {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (M : X.Modules) : ℕ :=
  let η := genericPoint X
  letI := stalkModule M η
  Module.finrank X.functionField ↑(M.presheaf.stalk η)

/-- On a Noetherian integral regular scheme, a torsion-free coherent sheaf
embeds in a locally free sheaf of the same rank. Finite presentation expresses
coherence here. The same-rank embedding also answers the unrestricted-rank question. -/
theorem main :
    ∀ (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsIntegral X],
      (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) →
      ∀ M : X.Modules,
        SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) M →
        IsStalkwiseTorsionFree M →
        ∃ E : X.Modules,
          SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) E ∧
          SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) E ∧
          genericRank E = genericRank M ∧ ∃ f : M ⟶ E, Mono f := by
  sorry

end OMA.S_mo_423537
