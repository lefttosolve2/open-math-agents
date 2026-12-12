import OMAStatements.S_mse_3225094
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3225094.main := by
  intro u h1 hr
  have u2 : u 2 = 2 := by
    have := hr 1 le_rfl
    simp [h1] at this
    exact this
  have hrec : ∀ n, 2 ≤ n → u (n + 1) = u n ^ 2 + u n + 1 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have A := hr (m + 1) (by omega)
    have B := hr m (by omega)
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)] at A
    rw [A]
    omega
  have pos : ∀ n, 2 ≤ n → 1 ≤ u n := by
    intro n hn
    rcases Nat.lt_or_ge n 3 with h | h
    · rw [show n = 2 by omega, u2]
      norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hrec m (by omega)]
      omega
  intro n hn ⟨r, hrr⟩
  rcases Nat.lt_or_ge n 3 with h | h
  · rw [show n = 2 by omega, u2] at hrr
    rcases Nat.lt_or_ge r 2 with h' | h'
    · interval_cases r <;> omega
    · nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hrec m (by omega)] at hrr
    have hv := pos m (by omega)
    have l1 : u m < r := by
      by_contra hc
      push_neg at hc
      nlinarith [Nat.mul_le_mul hc hc]
    have l2 : r < u m + 1 := by
      by_contra hc
      push_neg at hc
      nlinarith [Nat.mul_le_mul hc hc]
    omega
