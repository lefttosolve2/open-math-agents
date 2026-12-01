import OMAReductions.R_oeis_a079390_R1

open OMA.S_oeis_a079390 in
theorem OMA.solution : OMA.R_oeis_a079390_R1.H1 := by
  have e : ∀ k : ℕ, k % 2 = 0 → k.minFac = 2 := fun k h => (Nat.minFac_eq_two_iff k).2 (by omega)
  refine fun n hn => ⟨fun ⟨p, q⟩ m hm1 h => ?_, fun r => ?_⟩
  · have : n % 2 = 1 := p.eq_two_or_odd.resolve_left (by omega)
    unfold a
    rw [p.minFac_eq, q.minFac_eq, e (n + 1) (by omega)]
    by_cases hm : m % 2 = 0
    · rw [e m hm, e (m + 2) (by omega)]
      nlinarith [Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left 2 (Nat.minFac_le (by omega : 0 < m + 1)))]
    · rw [e (m + 1) (by omega)]
      nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_right 2 (Nat.minFac_le (by omega : 0 < m)))
        (Nat.minFac_le (by omega : 0 < m + 2))]
  · by_contra h
    have g := r (n - 1) (by omega) (by omega)
    unfold a at g
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega,
      e n (by omega), e (n + 2) (by omega)] at g
    have := Nat.mul_le_mul_right (n + 1).minFac
      (Nat.mul_le_mul_right 2 (Nat.minFac_prime (by omega : n - 1 ≠ 1)).two_le)
    omega
