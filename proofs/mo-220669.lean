import OMAStatements.S_mo_220669
import Mathlib

/-! The Chinese remainder theorem, from Mathlib's `Nat.chineseRemainder`. -/

theorem OMA.solution : type_of% @OMA.S_mo_220669.main := by
  intro m n a b h
  exact ⟨Nat.chineseRemainder h a b, (Nat.chineseRemainder h a b).2.1,
    (Nat.chineseRemainder h a b).2.2⟩
