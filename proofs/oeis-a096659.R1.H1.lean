import OMAReductions.R_oeis_a096659_R1
import Mathlib

lemma oma_a096659_euler_prime : ∀ y : ℕ, y ≤ 39 → (y ^ 2 + y + 41).Prime := by
  intro y hy
  interval_cases y <;> norm_num

theorem OMA.solution : OMA.R_oeis_a096659_R1.H1 := by
  intro n hn hn20
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨(m + 1) * m + 41, ?_⟩
  intro x hx
  have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h1]
  have hp := oma_a096659_euler_prime (x + m) (by omega)
  have e : x ^ 2 + (2 * m + 1) * x + ((m + 1) * m + 41)
      = (x + m) ^ 2 + (x + m) + 41 := by ring
  rw [e]
  exact hp
