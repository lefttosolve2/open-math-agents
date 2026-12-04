import OMAStatements.S_mo_151489
import Mathlib

open scoped PowerSeries

private lemma mo_gap {N k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ N) : ¬ (N.factorial + k).Prime := by
  intro hp
  have hd := Nat.dvd_factorial (by omega : 0 < k) hk'
  have h := hp.eq_one_or_self_of_dvd k (dvd_add hd (dvd_refl k))
  have hf := Nat.factorial_pos N
  omega

private lemma mo_coeff_mul (Q : Polynomial ℂ) (n : ℕ) :
    (PowerSeries.coeff n ((Q : ℂ⟦X⟧) * PowerSeries.mk (fun k => if k.Prime then 1 else 0))) =
      ∑ i ∈ Finset.range (n + 1), (Q.coeff i) * (if (n - i).Prime then 1 else 0) := by
  rw [PowerSeries.coeff_mul]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  simpa using (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (M := ℂ) (fun i j => (Q.coeff i) * (if j.Prime then 1 else 0)) n)

theorem OMA.solution : type_of% @OMA.S_mo_151489.main := by
  dsimp
  intro h
  rcases h with ⟨P, Q, hQ, hPQ⟩
  let N := P.natDegree + Q.natDegree + 2
  have hN : Q.natDegree + 2 ≤ N := by dsimp [N]; omega
  have hP : P.natDegree ≤ N.factorial := by
    have hf := Nat.self_le_factorial N
    dsimp [N] at *
    omega
  have hnone : ∀ n : ℕ, N.factorial + 2 ≤ n → ¬ n.Prime := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hlo hp
      by_cases hb : n ≤ N.factorial + N
      · have he : N.factorial + (n - N.factorial) = n := by omega
        have hg := mo_gap (N := N) (k := n - N.factorial) (by omega) (by omega)
        apply hg
        simpa [he] using hp
      · have e := congrArg (PowerSeries.coeff (R := ℂ) n) hPQ
        rw [mo_coeff_mul, Polynomial.coeff_coe,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n)] at e
        rw [Finset.sum_eq_single 0] at e
        · have e0 : Q.coeff 0 * (1 : ℂ) = 0 := by simpa [hp] using e
          apply hQ
          simpa using e0
        · intro b _ hne
          by_cases hd : Q.natDegree < b
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hd]
          · have hh := ih (n-b) (by omega) (by omega)
            simp [hh]
        · simp
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (N.factorial + 2)
  exact hnone p hle hp
