import OMAReductions.R_oeis_a210394_R1

open OMA.S_oeis_a210394

theorem OMA.nth_succ_le_two_mul (k : ℕ) :
    Nat.nth Nat.Prime (k + 1) ≤ 2 * Nat.nth Nat.Prime k := by
  have hk := Nat.prime_nth_prime k
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime k) hk.ne_zero
  refine le_trans ?_ h2
  by_contra hc
  exact absurd (Nat.le_nth_of_lt_nth_succ (not_le.1 hc) hp) (not_le.2 h1)

theorem OMA.S_succ (k : ℕ) : S (k + 1) = S k + Nat.nth Nat.Prime k := by
  unfold S
  rw [Finset.sum_range_succ]

theorem OMA.nth_le_S (k : ℕ) (hk : 3 ≤ k) : Nat.nth Nat.Prime k ≤ S k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := OMA.nth_succ_le_two_mul 2
    rw [Nat.nth_prime_two_eq_five] at h
    rw [OMA.R_oeis_a210394_R1.S_three, Nat.nth_prime_three_eq_seven]
    omega
  | succ k _ ih =>
    have h := OMA.nth_succ_le_two_mul k
    rw [OMA.S_succ]
    omega

theorem OMA.solution : OMA.R_oeis_a210394_R1.H2 := by
  intro n m hn hlo hhi hnp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hlo ⊢
  rw [OMA.S_succ] at hhi
  have h1 := OMA.nth_le_S k (by omega)
  have h10 : 10 ≤ S k := by
    have := OMA.R_oeis_a210394_R1.S_mono (show 3 ≤ k by omega)
    rwa [OMA.R_oeis_a210394_R1.S_three] at this
  generalize S k = N at *
  have hm : m ≤ 2 * N := by omega
  have ha : (m.minFac).Prime := Nat.minFac_prime (by omega)
  have hab : m.minFac ≤ m / m.minFac := Nat.minFac_le_div (by omega) hnp
  have e : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have ha2 := ha.two_le
  generalize m / m.minFac = b at *
  generalize m.minFac = a at *
  subst e
  have hbN : b ≤ N := by
    have : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha2
    omega
  have key : ∀ x y : ℕ, 0 < x → x < y → y ≤ N → x * y ∣ N.factorial := by
    intro x y hx hxy hy
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial hy)
    rw [Nat.factorial_succ, mul_comm]
    exact mul_dvd_mul_left _ (Nat.dvd_factorial hx (by omega))
  rcases lt_or_eq_of_le hab with h | h
  · exact key a b (by omega) h hbN
  · subst h
    have h2a : 2 * a ≤ N := by
      by_contra hc
      have : (N + 1) * (N + 1) ≤ (2 * a) * (2 * a) := Nat.mul_le_mul (by omega) (by omega)
      have : 10 * N ≤ N * N := Nat.mul_le_mul_right N h10
      nlinarith
    refine dvd_trans ?_ (key a (2 * a) (by omega) (by omega) h2a)
    exact ⟨2, by ring⟩
