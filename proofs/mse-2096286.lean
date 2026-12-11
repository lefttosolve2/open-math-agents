import OMAStatements.S_mse_2096286
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2096286.main := by
  have inner : ∀ k : ℕ, (∑ j ∈ Finset.Icc 1 k, (j : ℚ)) = k * (k + 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
  have S : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, 1 / (∑ j ∈ Finset.Icc 1 k, (j : ℚ))) = 2 - 2 / ((n : ℚ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, inner]
      push_cast
      first | (field_simp; ring) | field_simp
  constructor
  · intro n _
    rw [S]
    have : (0:ℚ) < 2 / ((n : ℚ) + 1) := by positivity
    linarith
  · intro r hr
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < 2 - r := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / (2 - r))
    have h := hr (n + 1) (by omega)
    rw [S] at h
    push_cast at h
    rw [div_lt_iff₀ hpos] at hn
    have hn0 : (0:ℚ) ≤ n := Nat.cast_nonneg n
    have h2 : 2 / ((n : ℚ) + 1 + 1) < 2 - r := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
