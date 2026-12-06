import OMAStatements.S_mo_330474

namespace OMA.P_mo_330474

/-- Proves that `[[a, -b], [b, a]]` induces a similarity scaling squared lengths by `a² + b²`,
achieving minimum squared length `a² + b²` on `ℤ² \ {0}` and trivial kernel when `(a, b) ≠ (0, 0)`. -/
theorem solution_main : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have hab_pos : 1 ≤ a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · rcases (show a ≤ -1 ∨ 1 ≤ a by omega) with h | h <;> nlinarith [sq_nonneg b]
    · rcases (show b ≤ -1 ∨ 1 ≤ b by omega) with h | h <;> nlinarith [sq_nonneg a]
  have hid : ∀ m n : ℤ, (a * m - b * n) ^ 2 + (b * m + a * n) ^ 2 = (a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) :=
    fun m n => by ring
  refine ⟨hid, ?_, ?_⟩
  · intro m n hmn
    have hmn_pos : 1 ≤ m ^ 2 + n ^ 2 := by
      rcases hmn with hm | hn
      · rcases (show m ≤ -1 ∨ 1 ≤ m by omega) with h | h <;> nlinarith [sq_nonneg n]
      · rcases (show n ≤ -1 ∨ 1 ≤ n by omega) with h | h <;> nlinarith [sq_nonneg m]
    rw [hid m n]
    nlinarith
  · intro m n h1 h2
    have hzero : (a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) = 0 := by
      rw [← hid m n, h1, h2]
      ring
    have hsq : m ^ 2 + n ^ 2 = 0 := by nlinarith
    exact ⟨by nlinarith [sq_nonneg n], by nlinarith [sq_nonneg m]⟩

end OMA.P_mo_330474

theorem OMA.solution : type_of% @OMA.S_mo_330474.main :=
  OMA.P_mo_330474.solution_main
