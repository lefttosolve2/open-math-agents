import OMAStatements.S_mo_151489
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_151489.main := by
  intro F
  rintro ⟨P, Q, hq0, hPQ⟩
  have hcoef : ∀ n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      Q.coeff p.1 * (if p.2.Prime then (1 : ℂ) else 0) = P.coeff n := by
    intro n
    have h := congrArg (PowerSeries.coeff n) hPQ
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro p _
    rw [Polynomial.coeff_coe]
    simp only [F, PowerSeries.coeff_mk]
  set m := P.natDegree + Q.natDegree + 2 with hm
  have hfact : 1 ≤ m.factorial := Nat.factorial_pos m
  have claim : ∀ n, m.factorial + 2 ≤ n → ¬ n.Prime := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn hp
      by_cases hle : n ≤ m.factorial + m
      · obtain ⟨k, rfl⟩ : ∃ k, n = m.factorial + k := ⟨n - m.factorial, by omega⟩
        have hk : k ∣ m.factorial := Nat.dvd_factorial (by omega) (by omega)
        have hkn : k ∣ m.factorial + k := (Nat.dvd_add_right hk).mpr dvd_rfl
        rcases (Nat.Prime.eq_one_or_self_of_dvd hp k hkn) with h | h <;> omega
      · have hPn : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hs := hcoef n
        rw [hPn, Finset.sum_eq_single (0, n)] at hs
        · simp only [hp, if_true, mul_one] at hs
          exact hq0 hs
        · rintro ⟨i, j⟩ hij hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
          simp only at hij
          have hi : i ≠ 0 := by
            rintro rfl
            apply hne
            simp only [zero_add] at hij
            rw [hij]
          by_cases hie : Q.natDegree < i
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hie, zero_mul]
          · have hj : ¬ j.Prime := ih j (by omega) (by omega)
            simp [hj]
        · intro h
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (m.factorial + 2)
  exact claim p hp1 hp2
