import OMAStatements.S_mo_490637
import Mathlib

theorem OMA.mo490637_nat : ∀ n ∈ Finset.Icc 7 150,
    ∑ k ∈ Finset.Icc 1 (n / 3), Nat.choose (2 * k - 1) k * Nat.choose (n - 2 * k) k ≤
      2 * ∑ k ∈ Finset.Icc 1 (n / 3), Nat.choose (2 * k - 1) k * Nat.choose (n - 1 - 2 * k) k := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_490637.main := by
  intro n hn
  have h := OMA.mo490637_nat n hn
  have hn7 : 7 ≤ n := (Finset.mem_Icc.mp hn).1
  have hD : (0 : ℚ) < ∑ k ∈ Finset.Icc 1 (n / 3), OMA.S_mo_490637.w k := by
    apply Finset.sum_pos
    · intro k _
      unfold OMA.S_mo_490637.w
      exact_mod_cast Nat.choose_pos (by omega)
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
  unfold OMA.S_mo_490637.E
  rw [ge_iff_le, ← mul_div_assoc, div_le_div_iff_of_pos_right hD]
  unfold OMA.S_mo_490637.w
  have h' : ((∑ k ∈ Finset.Icc 1 (n / 3), Nat.choose (2 * k - 1) k * Nat.choose (n - 2 * k) k : ℕ) : ℚ) ≤
      ((2 * ∑ k ∈ Finset.Icc 1 (n / 3), Nat.choose (2 * k - 1) k * Nat.choose (n - 1 - 2 * k) k : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at h'
  exact h'
