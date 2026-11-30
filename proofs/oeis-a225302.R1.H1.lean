import OMAReductions.R_oeis_a225302_R1

/-!
Proof of `oeis-a225302.R1.H1`:
If `n ≥ 1` satisfies `Crit n` (so `n % 3 = 1` and none of `(n - 1, 3n + 1)`, `(2n - 1, 4n + 1)`,
`(n + 1, n + 2)` consists of two primes), then no prime `p` has both `n * (p - 1) - 1` and
`n * (p + 1) + 1` prime, since modulo 3 one of `p`, `n * (p - 1) - 1`, `n * (p + 1) + 1` is
divisible by 3 and hence must equal 3.
-/

open OMA.S_oeis_a225302

private lemma eq_three_of_prime_mod_three {m : ℕ} (hm : m.Prime) (h3 : m % 3 = 0) : m = 3 := by
  have hdvd : 3 ∣ m := Nat.dvd_of_mod_eq_zero h3
  exact ((Nat.dvd_prime hm).mp hdvd).resolve_left (by decide) |>.symm

theorem OMA.solution : OMA.R_oeis_a225302_R1.H1 := by
  intro n hn hcrit ⟨p, hp, hq, hr⟩
  obtain ⟨hn3, hc1, hc2, hc3⟩ := hcrit
  have hp2 : 2 ≤ p := hp.two_le
  have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hp3 : p = 3 := eq_three_of_prime_mod_three hp h0
    subst hp3
    have hq' : (2 * n - 1).Prime := by
      have : n * (3 - 1) - 1 = 2 * n - 1 := by omega
      rwa [← this]
    have hr' : (4 * n + 1).Prime := by
      have : n * (3 + 1) + 1 = 4 * n + 1 := by omega
      rwa [← this]
    exact hc2 ⟨hq', hr'⟩
  · have hr3 : (n * (p + 1) + 1) % 3 = 0 := by
      have : (n * (p + 1) + 1) % 3 = ((n % 3) * ((p % 3 + 1) % 3) + 1) % 3 := by
        simp [Nat.add_mod, Nat.mul_mod]
      rw [this, hn3, h1]
    have heq : n * (p + 1) + 1 = 3 := eq_three_of_prime_mod_three hr hr3
    have hge : 3 ≤ n * (p + 1) := by nlinarith
    omega
  · have hpm1 : 1 ≤ p - 1 := by omega
    have hge1 : 1 ≤ n * (p - 1) := Nat.mul_pos hn hpm1
    have hq3 : (n * (p - 1) - 1) % 3 = 0 := by
      have hnp : n * (p - 1) % 3 = 1 := by
        have hpm : (p - 1) % 3 = 1 := by omega
        rw [Nat.mul_mod, hn3, hpm]
      omega
    have heq : n * (p - 1) - 1 = 3 := eq_three_of_prime_mod_three hq hq3
    have h4 : n * (p - 1) = 4 := by omega
    have hn_le : n ≤ 4 := Nat.le_of_dvd (by decide) ⟨p - 1, h4.symm⟩
    have hcases : (n = 1 ∧ p = 5) ∨ (n = 4 ∧ p = 2) := by
      have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc3 ⟨by decide, by decide⟩
    · exact hc1 ⟨by decide, by decide⟩
