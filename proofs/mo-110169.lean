import OMAStatements.S_mo_110169
import Mathlib
open OMA.S_mo_110169
theorem OMA.solution : type_of% @OMA.S_mo_110169.main := by
  intro n c hp _
  have h : coneFaces n c = shape n c := by
    ext p
    change level p < n - dist₁ p c ↔ _
    change level p < n - dist₁ p c ↔ dist₁ p c ≤ n-2 ∨ (dist₁ p c = n-1 ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 0)
    unfold level dist₁
    rcases abs_choice (p.1-c.1) with hx | hx <;> rcases abs_choice (p.2-c.2) with hy | hy <;> rw [hx, hy] <;> omega
  exact ⟨h, congrArg edge h⟩
