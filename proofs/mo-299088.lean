import OMAStatements.S_mo_299088
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_299088.main := by
  intro G _
  classical
  constructor
  · intro h a b c d
    have := h (Subgroup.closure ({a,b,c,d} : Finset G)) ⟨{a,b,c,d}, Finset.card_le_four, rfl⟩ ⟨a, Subgroup.subset_closure (by simp)⟩ ⟨b, Subgroup.subset_closure (by simp)⟩ ⟨c, Subgroup.subset_closure (by simp)⟩ ⟨d, Subgroup.subset_closure (by simp)⟩
    simpa [commutatorElement_def, Subtype.ext_iff] using congrArg Subtype.val this
  · intro h H _ a b c d
    apply Subtype.ext
    simpa [commutatorElement_def] using h a b c d
