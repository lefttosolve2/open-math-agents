import OMAStatements.S_mo_248720
import Mathlib

/-!
# Disproof of the formal statement for MathOverflow 248720

Nothing in the statement asks the manifold `M` to be nonempty. Take the circle group
`G = Circle` (a Lie group of dimension `g = 1`) acting on the empty manifold `M` of dimension
`m = 0`. The action is vacuously smooth and free. The orbit space is empty, so it is Hausdorff,
second countable and charted on `ℝ^q` for every `q`, in particular `q = 0`. But `0 + 1 ≠ 0`.
-/

open scoped Manifold ContDiff
open MulAction

namespace OMA.DMO248720

instance : MulAction Circle Empty where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : IsEmpty (orbitRel.Quotient Circle Empty) := by
  constructor
  intro x
  induction x using Quotient.inductionOn with
  | h a => exact isEmptyElim a

instance : TopologicalSpace Empty := ⊥

instance : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty :=
  ChartedSpace.empty _ _

instance : ContMDiffSMul (𝓡 1) (𝓡 0) ∞ Circle Empty where
  contMDiff_smul x := isEmptyElim x.2

end OMA.DMO248720

open OMA.DMO248720 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248720.main) := by
  intro H
  have : LieGroup (𝓡 1) ∞ Circle := LieGroup.of_le le_top
  have key := H 1 0 0 Circle Empty (fun _ x _ => isEmptyElim x)
    ⟨fun x => isEmptyElim x⟩ inferInstance (ChartedSpace.empty _ _)
  omega
