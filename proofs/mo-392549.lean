import OMAStatements.S_mo_392549
import Mathlib

/-!
# Disproof of the formal statement for MathOverflow 392549

Nothing in the statement asks the scheme `V` to be nonempty. The empty scheme with its unique
morphism to `Spec ℚ` is smooth, separated, locally of finite type and quasi-compact (it is an open
immersion with empty source). Every subset of an empty space is dense, so the density hypothesis
holds for every number field `K`. But there is no morphism `Spec ℚ ⟶ ∅`, because `Spec ℚ` has a
point. So the empty scheme refutes the statement.
-/

open AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392549.main) := by
  intro H
  have hqc : QuasiCompact (Scheme.emptyTo (Spec (.of ℚ))) := by
    constructor
    intro U _ _
    exact Set.Subsingleton.isCompact (fun x => isEmptyElim x)
  obtain ⟨f, -⟩ := H ∅ (Scheme.emptyTo _) inferInstance inferInstance inferInstance hqc
    (fun _ _ _ _ _ _ x => isEmptyElim x)
  exact isEmptyElim (f (IsLocalRing.closedPoint ℚ))
