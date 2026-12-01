import OMAStatements.S_arxiv_1810_12693
import Mathlib

namespace OMA.POpUnits

/-- The inverse-transpose isomorphism. -/
noncomputable def opUnitsEquiv (D : Type*) [Ring D] (m : ℕ) :
    (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ ≃* (Matrix (Fin m) (Fin m) D)ˣ :=
  (Units.mapEquiv (RingEquiv.mopMatrix (m := Fin m) (α := D)).toMulEquiv).trans
    (Units.opEquiv.trans (MulEquiv.inv' (Matrix (Fin m) (Fin m) D)ˣ).symm)

theorem opUnitsEquiv_apply (D : Type*) [Ring D] (m : ℕ)
    (g : (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ) :
    (↑(opUnitsEquiv D m g) : Matrix (Fin m) (Fin m) D) =
      (↑(g⁻¹) : Matrix (Fin m) (Fin m) Dᵐᵒᵖ).transpose.map MulOpposite.unop := by
  rfl

end OMA.POpUnits

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_12693.main := by
  intro D _ m
  exact ⟨OMA.POpUnits.opUnitsEquiv D m, OMA.POpUnits.opUnitsEquiv_apply D m⟩
