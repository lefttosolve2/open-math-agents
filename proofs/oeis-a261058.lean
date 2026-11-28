import OMAStatements.S_oeis_a261058
import Mathlib

namespace OMA.S_oeis_a261058
open PowerSeries

theorem key (S F g H : ℚ⟦X⟧) (h1 : S ^ 2 = 1 - 4 * X * (1 - X ^ 2)) (h3 : F * S = 1)
    (h4 : 2 * (1 - X ^ 2) * (X * g) = 1 - S) (h5 : H = F * (X * g)) :
    (4 - 16 * X - 4 * X ^ 2 + 32 * X ^ 3 - 16 * X ^ 5) * (derivative ℚ H) +
      (-8 - 8 * X + 64 * X ^ 2 - 56 * X ^ 4) * H + (-4 + 12 * X ^ 2) = 0 := by
  have d2 : derivative ℚ (2 : ℚ⟦X⟧) = 0 := by
    have : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat (C : ℚ →+* ℚ⟦X⟧) 2).symm
    rw [this]; exact derivative_C
  have d4 : derivative ℚ (4 : ℚ⟦X⟧) = 0 := by
    have : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat (C : ℚ →+* ℚ⟦X⟧) 4).symm
    rw [this]; exact derivative_C
  have hdP : derivative ℚ (1 - 4 * X * (1 - X ^ 2) : ℚ⟦X⟧) = -4 + 12 * X ^ 2 := by
    simp [Derivation.leibniz, d4]
    ring
  have e1 : 2 * S * derivative ℚ S = -4 + 12 * X ^ 2 := by
    have := congrArg (derivative ℚ) h1
    rw [hdP] at this
    simpa [derivative_pow, Derivation.leibniz, two_mul, smul_eq_mul] using (by
      rw [← this]; simp [pow_two, Derivation.leibniz, smul_eq_mul]; ring)
  have e2 : derivative ℚ F * S + F * derivative ℚ S = 0 := by
    have := congrArg (derivative ℚ) h3
    simpa [Derivation.leibniz, smul_eq_mul, add_comm, mul_comm] using this
  have e3 : 2 * derivative ℚ F * (1 - 4 * X * (1 - X ^ 2)) + F * (-4 + 12 * X ^ 2) = 0 := by
    rw [← h1, ← e1]
    linear_combination (2 * S) * e2
  have hK : F = 1 + 2 * (1 - X ^ 2) * H := by
    have : 2 * (1 - X ^ 2) * H = F - 1 := by
      rw [h5]
      calc 2 * (1 - X ^ 2) * (F * (X * g)) = F * (2 * (1 - X ^ 2) * (X * g)) := by ring
        _ = F - 1 := by rw [h4]; linear_combination (-1) * h3
    rw [this]; ring
  have hdK : derivative ℚ F = 2 * (1 - X ^ 2) * derivative ℚ H - 4 * X * H := by
    rw [hK]
    simp [Derivation.leibniz, d2, smul_eq_mul]
    ring
  rw [hdK, hK] at e3
  linear_combination e3

theorem key2 (S F g H : ℚ⟦X⟧) (h1 : S ^ 2 = 1 - 4 * X * (1 - X ^ 2)) (h3 : F * S = 1)
    (h4 : 2 * (1 - X ^ 2) * (X * g) = 1 - S) (h5 : H = F * (X * g)) :
    (4 + 4 * X - 84 * X ^ 2 + 12 * X ^ 3 + 160 * X ^ 4 - 16 * X ^ 5 - 80 * X ^ 6) *
        (derivative ℚ H) +
      (-8 - 48 * X + 24 * X ^ 2 + 320 * X ^ 3 - 56 * X ^ 4 - 280 * X ^ 5) * H +
      (-4 - 20 * X + 12 * X ^ 2 + 60 * X ^ 3) = 0 := by
  have := key S F g H h1 h3 h4 h5
  linear_combination (1 + 5 * X) * this

end OMA.S_oeis_a261058

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a261058.main := by
  intro S F g H h1 h2 h3 h4 h5 n hn
  have E := OMA.S_oeis_a261058.key2 S F g H h1 h3 h4 h5
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have E2 := congrArg (PowerSeries.coeff (m + 6)) E
  have oc : ∀ (c : ℕ) [c.AtLeastTwo] (f : ℚ⟦X⟧) (k : ℕ),
      PowerSeries.coeff k ((OfNat.ofNat c : ℚ⟦X⟧) * f) = (OfNat.ofNat c : ℚ) * PowerSeries.coeff k f := by
    intro c _ f k
    rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) c, PowerSeries.coeff_C_mul]
  have c0 : ∀ (c : ℕ) [c.AtLeastTwo] (k : ℕ), 0 < k →
      PowerSeries.coeff k (OfNat.ofNat c : ℚ⟦X⟧) = 0 := by
    intro c _ k hk
    have := oc c 1 k
    rw [mul_one, PowerSeries.coeff_one] at this
    rw [this]; simp [Nat.pos_iff_ne_zero.mp hk]
  simp only [add_mul, sub_mul, neg_mul, map_neg, map_add, map_sub, mul_assoc, PowerSeries.coeff_X_pow_mul',
    oc, c0 _ _ (by omega : 0 < m + 6), map_zero] at E2
  have xm : ∀ f : ℚ⟦X⟧, coeff (m + 6) (X * f) = coeff (m + 5) f := fun f =>
    PowerSeries.coeff_succ_X_mul (m + 5) f
  have x1 : coeff (m + 6) (X : ℚ⟦X⟧) = 0 := by
    rw [PowerSeries.coeff_X]; simp
  have x3 : coeff (m + 6) (X ^ 3 : ℚ⟦X⟧) = 0 := by
    rw [PowerSeries.coeff_X_pow]; simp
  have x2 : coeff (m + 6) (X ^ 2 : ℚ⟦X⟧) = 0 := by
    rw [PowerSeries.coeff_X_pow]; simp
  simp only [xm, x1, x3, x2, if_pos (show 2 ≤ m + 6 by omega), if_pos (show 3 ≤ m + 6 by omega),
    if_pos (show 4 ≤ m + 6 by omega), if_pos (show 5 ≤ m + 6 by omega), if_pos (show 6 ≤ m + 6 by omega),
    PowerSeries.coeff_derivative,
    show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega,
    show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega,
    show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
    show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega,
    show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega] at E2 ⊢
  push_cast at E2 ⊢
  simp only [add_assoc, Nat.reduceAdd] at E2 ⊢
  linarith
