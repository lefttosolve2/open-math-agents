import OMAStatements.S_mo_513707
import Mathlib

/-!
# Trivial abelianization from four relator exponent sums (MathOverflow 513707)

Solves the linear system `-a + b = 0`, `-3b + c + d = 0`, `2a - 3b + 2c = 0`, and
`a - 2b + c = 0` in an arbitrary additive abelian group `G` by `abel` and `add_left_cancel`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hba : b = a := by
    have : -a + a = -a + b := by rw [neg_add_cancel, h₁]
    exact (add_left_cancel this).symm
  have hca : c = a := by
    have h7' : -a + c = 0 := by
      calc -a + c = a - (2 : ℤ) • a + c := by abel
        _ = a - (2 : ℤ) • b + c := by rw [hba]
        _ = 0 := h₇
    have : -a + a = -a + c := by rw [neg_add_cancel, h7']
    exact (add_left_cancel this).symm
  have ha0 : a = 0 := by
    calc a = (2 : ℤ) • a - (3 : ℤ) • a + (2 : ℤ) • a := by abel
      _ = (2 : ℤ) • a - (3 : ℤ) • b + (2 : ℤ) • c := by rw [hba, hca]
      _ = 0 := h₆
  have hb0 : b = 0 := by rw [hba, ha0]
  have hc0 : c = 0 := by rw [hca, ha0]
  have hd0 : d = 0 := by
    calc d = -(3 : ℤ) • (0 : G) + 0 + d := by abel
      _ = -(3 : ℤ) • b + c + d := by rw [hb0, hc0]
      _ = 0 := h₂
  exact ⟨ha0, hb0, hc0, hd0⟩
