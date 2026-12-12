import OMAStatements.S_mo_229443

-- Credit: @para1lel

namespace OMA.R_mo_229443_R1

open Cardinal Module

private structure RightMatch where
  F : Type
  ring : DivisionRing F
  V : Type
  group : AddCommGroup V
  left : Module F V
  right : Module Fᵐᵒᵖ V
  commute : SMulCommClass Fᵐᵒᵖ F V
  indices : Type
  infinite : Infinite indices
  basis : Basis indices Fᵐᵒᵖ V
  matchRank : Module.rank Fᵐᵒᵖ V = Module.rank Fᵈᵐᵃ (V →ₗ[Fᵐᵒᵖ] F)

private lemma dimensions {F V ι : Type} [DivisionRing F] [AddCommGroup V]
    [Module F V] [Module Fᵐᵒᵖ V] [Infinite ι] (b : Basis ι Fᵐᵒᵖ V) :
    Module.rank F (V →ₗ[Fᵐᵒᵖ] F) = #F ^ #ι ∧ #V = max #ι #F := by
  have e := b.constr F (M' := F)
  have hp : Module.rank F (ι → F) = #(ι → F) := rank_fun_infinite
  constructor
  · rw [← e.rank_eq, hp, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
  · rw [b.repr.toEquiv.cardinal_eq, Cardinal.mk_finsupp_of_infinite, Cardinal.mk_mulOpposite]

private lemma left_match_iff {F V ι : Type} [DivisionRing F] [AddCommGroup V]
    [Module F V] [Module Fᵐᵒᵖ V] [Infinite ι] (b : Basis ι Fᵐᵒᵖ V) :
    Module.rank F V = Module.rank F (V →ₗ[Fᵐᵒᵖ] F) ↔
      #F ^ #ι = #F ∧ ∃ x : F → V, LinearIndependent F x := by
  classical
  obtain ⟨hdual, hsize⟩ := dimensions b
  have hlarge : #ι < #F ^ #ι :=
    (Cardinal.cantor #ι).trans_le
      (Cardinal.power_le_power_right (Cardinal.two_le_iff_one_lt.mpr
        (Cardinal.one_lt_iff_nontrivial.mpr inferInstance)))
  have hupper : Module.rank F V ≤ max #ι #F := by
    rw [← hsize]
    exact rank_le_card F V
  rw [hdual]
  constructor
  · intro hr
    have absorption : #F ^ #ι = #F := by
      apply le_antisymm
      · have h : #F ^ #ι ≤ max #ι #F := hr ▸ hupper
        by_contra! hnot
        exact (not_lt_of_ge h) (max_lt_iff.mpr ⟨hlarge, hnot⟩)
      · have h := Cardinal.mk_le_of_injective
          (f := fun a : F => fun _ : ι => a) (fun _ _ he => congrFun he (Classical.arbitrary ι))
        simpa only [Cardinal.mk_arrow, Cardinal.lift_id] using h
    refine ⟨absorption, ?_⟩
    let c := Module.Free.chooseBasis F V
    have hc : #(Module.Free.ChooseBasisIndex F V) = #F := c.mk_eq_rank''.trans (hr.trans absorption)
    obtain ⟨e⟩ := (Cardinal.lift_mk_eq'.mp (congrArg Cardinal.lift hc.symm))
    exact ⟨c ∘ e, c.linearIndependent.comp e e.injective⟩
  · rintro ⟨hab, x, hx⟩
    rw [hab]
    apply le_antisymm _ hx.cardinal_le_rank
    simpa only [max_eq_right (hlarge.le.trans_eq hab)] using hupper

private def HasNormalizedLeftRank (D : RightMatch) : Prop :=
  letI := D.ring
  letI := D.group
  letI := D.left
  #D.F ^ #D.indices = #D.F ∧ ∃ x : D.F → D.V, LinearIndependent D.F x

/-- An infinite-dimensional bimodule with matching original and dual right ranks. -/
def H1 : Prop := Nonempty RightMatch

/-- If the right-rank matching problem is feasible, it is feasible with cardinal absorption
for the right-basis index and a field-sized independent family for the left action. -/
def H2 : Prop := Nonempty RightMatch → ∃ D : RightMatch, HasNormalizedLeftRank D

theorem main : H1 → H2 → type_of% @OMA.S_mo_229443.main := by
  intro h₁ h₂
  obtain ⟨D, hD⟩ := h₂ h₁
  letI := D.ring
  letI := D.group
  letI := D.left
  letI := D.right
  letI := D.commute
  letI := D.infinite
  have hInfinite : ¬ Module.Finite D.Fᵐᵒᵖ D.V := by
    rw [← Module.rank_lt_aleph0_iff, ← D.basis.mk_eq_rank'', not_lt]
    exact Cardinal.aleph0_le_mk D.indices
  exact ⟨D.F, D.ring, D.V, D.group, D.left, D.right, D.commute, hInfinite,
    (left_match_iff D.basis).2 hD, D.matchRank⟩

end OMA.R_mo_229443_R1
