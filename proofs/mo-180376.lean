import OMAStatements.S_mo_180376
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180376.main := by
  intro M₁ M₂ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    simp only [OMA.S_mo_180376.op, smul_add, Prod.mk.injEq, mul_assoc, and_true]
    rw [← mul_smul, ← mul_smul, ← mul_smul, mul_comm c2 b2, mul_comm c2 a2, add_assoc, mul_smul a2 b2]
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [OMA.S_mo_180376.op, Prod.mk.injEq, mul_comm a2 b2, and_true]
    exact add_comm _ _
  · rintro ⟨a1, a2⟩
    simp [OMA.S_mo_180376.op]
