import OMAReductions.R_oeis_a071558_R2

namespace TwinDescent

theorem forced {m k p : ℕ} (hm : 17261 < m) (hk : 1 ≤ k)
    (hl : (m * k - 1).Prime) (hr : (m * k + 1).Prime)
    (hp : p = 2 ∨ p = 3) (hn : ¬ p ∣ m) : p ∣ k := by
  have hm_le : m ≤ m * k := by
    simpa using Nat.mul_le_mul_left m hk
  have hp_ge : 2 ≤ p := by omega
  have hp_lt_l : p < m * k - 1 := by omega
  have hp_lt_r : p < m * k + 1 := by omega
  have hleft : ¬ p ∣ m * k - 1 := by
    rw [Nat.dvd_prime_two_le hl hp_ge]
    exact ne_of_lt hp_lt_l
  have hright : ¬ p ∣ m * k + 1 := by
    rw [Nat.dvd_prime_two_le hr hp_ge]
    exact ne_of_lt hp_lt_r
  have hprod : p ∣ m * k := by
    rw [Nat.dvd_iff_mod_eq_zero] at hleft hright ⊢
    rcases hp with rfl | rfl <;> omega
  have hprime : p.Prime := by
    rcases hp with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  exact (hprime.dvd_mul.mp hprod).resolve_left hn

end TwinDescent

theorem OMA.solution : OMA.R_oeis_a071558_R2.H1 := by
  intro m k p hm hk hl hr hp hn
  exact TwinDescent.forced hm hk hl hr hp hn
