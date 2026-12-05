import OMAStatements.S_mo_151489
import Mathlib

/-!
Suppose `Q * F = P` with `Q.coeff 0 ≠ 0`, put `K = deg Q + deg P + 2` and `M = K!`. The numbers
`M + 2, ..., M + K` are composite (`k` divides `M + k`). Let `p` be the least prime `≥ M + 2`; then
`p > M + K`, so `p > deg P` and the coefficient of `X ^ p` in `Q * F` is zero. In that
coefficient, `∑ Q_i F_(p - i)`, the terms with `i > deg Q` vanish, and for `1 ≤ i ≤ deg Q` the
index `p - i` lies in `[M + 2, p)`, hence is not prime, so `F_(p - i) = 0`. What remains is
`Q_0 * F_p = Q_0`, which is therefore zero: a contradiction.
-/

open scoped PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_151489.main := by
  intro F
  rintro ⟨P, Q, hQ0, hPQ⟩
  have hK : ∃ K, K = Q.natDegree + P.natDegree + 2 := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ := hK
  have hM : ∃ M, M = K.factorial := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ := hM
  have hMpos : 0 < M := by
    rw [hMdef]
    exact Nat.factorial_pos K
  have hcomp : ∀ k, 2 ≤ k → k ≤ K → ¬ (M + k).Prime := by
    intro k hk2 hkK hp
    have hdvd : k ∣ M + k := by
      rw [hMdef]
      exact Nat.dvd_add (Nat.dvd_factorial (by omega) hkK) (dvd_refl k)
    rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
  have hex : ∃ p, M + 2 ≤ p ∧ p.Prime := Nat.exists_infinite_primes (M + 2)
  classical
  obtain ⟨p, ⟨hpge, hpprime⟩, hpmin⟩ :
      ∃ p, (M + 2 ≤ p ∧ p.Prime) ∧ ∀ m, m < p → ¬ (M + 2 ≤ m ∧ m.Prime) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hbig : M + K < p := by
    by_contra hle
    refine hcomp (p - M) (by omega) (by omega) ?_
    rw [show M + (p - M) = p by omega]
    exact hpprime
  have hcoef := congrArg (PowerSeries.coeff p) hPQ
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at hcoef
  rw [Finset.sum_eq_single (0, p)] at hcoef
  · apply hQ0
    have hF : PowerSeries.coeff p F = 1 := by
      simp only [F, PowerSeries.coeff_mk, if_pos hpprime]
    have hcoef' : PowerSeries.coeff 0 (Q : ℂ⟦X⟧) * PowerSeries.coeff p F = 0 := hcoef
    rw [hF, mul_one, Polynomial.coeff_coe] at hcoef'
    exact hcoef'
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hij' : i + j = p := hij
    by_cases hi : Q.natDegree < i
    · show PowerSeries.coeff i (Q : ℂ⟦X⟧) * PowerSeries.coeff j F = 0
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    · have hi0 : i ≠ 0 := by
        rintro rfl
        apply hne
        rw [zero_add] at hij'
        rw [hij']
      have hj : ¬ j.Prime := fun hjp => hpmin j (by omega) ⟨by omega, hjp⟩
      show PowerSeries.coeff i (Q : ℂ⟦X⟧) * PowerSeries.coeff j F = 0
      have hF : PowerSeries.coeff j F = 0 := by
        simp only [F, PowerSeries.coeff_mk, if_neg hj]
      rw [hF, mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add p)) h
