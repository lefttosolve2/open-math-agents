import OMAStatements.S_arxiv_1810_12693

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_12693.main := by
  intro D _ m
  let p : (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ ≃* (Matrix (Fin m) (Fin m) D)ˣᵐᵒᵖ :=
    (Units.mapEquiv (RingEquiv.mopMatrix (m := Fin m) (α := D)).toMulEquiv).trans Units.opEquiv
  refine ⟨p.trans (MulEquiv.inv' _).symm, ?_⟩
  intro g
  have h : (p g).unop⁻¹ = (p g⁻¹).unop := by rw [map_inv]; rfl
  change (↑((p g).unop⁻¹) : Matrix (Fin m) (Fin m) D) = _
  rw [h]
  rfl
