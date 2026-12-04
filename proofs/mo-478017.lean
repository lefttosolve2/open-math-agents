import OMAStatements.S_mo_478017

/-! This exact existence target is near-vacuous: neither unknown is required
nonzero. The zero matrices solve every residual identically.
Source Paul Deerock, MO478017; formal target @AndrewG179, commit88d2561af9.
-/

theorem OMA.solution : type_of% @OMA.S_mo_478017.main := by
  intros
  refine ⟨0, 0, ?_, ?_⟩ <;> ext i j <;> simp [OMA.S_mo_478017.meanM]
