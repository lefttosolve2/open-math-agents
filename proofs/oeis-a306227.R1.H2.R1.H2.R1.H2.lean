import OMAReductions.R_oeis_a306227_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a306227.R1.H2.R1.H2.R1.H2: the two-squares criterion gives two distinct triangular numbers.
-- By Fermat–Euler (`Nat.eq_sq_add_sq_iff`), `4 r + 1 = a^2 + b^2`. Since `4 r + 1` is odd and not a
-- square, `0 < b < a` after ordering, and `a - b = 2 y + 1` is odd. With `z = y + b`,
-- `y (y + 1) + z (z + 1) = 2 r`, so `r = T(y) + T(z)` with `y < z`.

namespace OMAa306227Tri

theorem of_pair (r a b : ℕ) (h : 4 * r + 1 = a ^ 2 + b ^ 2) (hb : 0 < b) (hab : b < a) :
    ∃ y z : ℕ, y < z ∧ r = y * (y + 1) / 2 + z * (z + 1) / 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨y, hy⟩
  · subst hk
    have : 4 * r + 1 = 2 * (b ^ 2 + 2 * b * k + 2 * k ^ 2) := by rw [h]; ring
    omega
  · subst hy
    refine ⟨y, y + b, by omega, ?_⟩
    have h2 : 2 * r = y * (y + 1) + (y + b) * (y + b + 1) := by nlinarith
    obtain ⟨u, hu⟩ := Nat.even_mul_succ_self y
    obtain ⟨v, hv⟩ := Nat.even_mul_succ_self (y + b)
    rw [hu, hv] at h2 ⊢
    omega

theorem tri : OMA.R_oeis_a306227_R1_H2_R1_H2_R1.H2 := by
  intro r ⟨hns, hev⟩
  obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.2 (fun q hq h3 => by
    have hp := Nat.prime_of_mem_primeFactors hq
    rw [← Nat.factorization_def _ hp]
    exact hev q hp h3)
  have nsq : ∀ t : ℕ, 4 * r + 1 ≠ t ^ 2 := fun t ht => hns ⟨t, by rw [ht]; ring⟩
  rcases lt_trichotomy x y with hlt | heq | hgt
  · rcases Nat.eq_zero_or_pos x with h0 | hx
    · subst h0; exact absurd (by rw [hxy]; ring) (nsq y)
    · exact of_pair r y x (by rw [hxy]; ring) hx hlt
  · subst heq
    have : 4 * r + 1 = 2 * x ^ 2 := by rw [hxy]; ring
    omega
  · rcases Nat.eq_zero_or_pos y with h0 | hy
    · subst h0; exact absurd (by rw [hxy]; ring) (nsq x)
    · exact of_pair r x y hxy hy hgt

end OMAa306227Tri

theorem OMA.solution : OMA.R_oeis_a306227_R1_H2_R1_H2_R1.H2 := OMAa306227Tri.tri
