import OMAStatements.S_mo_151489

open scoped PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_151489.main := by
  dsimp only
  rintro ⟨P, Q, hQ, he⟩
  let F : ℂ⟦X⟧ := PowerSeries.mk fun n => if n.Prime then 1 else 0
  change (Q : ℂ⟦X⟧) * F = (P : ℂ⟦X⟧) at he
  let d := Q.natDegree
  let M := max (P.natDegree + 1) (d + 2)
  let N := M.factorial + 2
  have hP : P.natDegree < N := by
    have ha : P.natDegree + 1 ≤ M := le_max_left _ _
    have hb := Nat.self_le_factorial M
    unfold N
    omega
  have hM : d + 2 ≤ M := le_max_right _ _
  have seed (n : ℕ) (hn : N ≤ n) (hn' : n < N + d) : ¬n.Prime := by
    let j := n - M.factorial
    have hj : n = M.factorial + j := by
      dsimp [j, N] at *
      omega
    have hj₁ : 2 ≤ j := by dsimp [N] at hn; omega
    have hj₂ : j ≤ M := by dsimp [N] at hn'; omega
    have hj₃ : j < n := by have := Nat.factorial_pos M; omega
    have hdvd : j ∣ n := by
      rw [hj]
      exact dvd_add (Nat.dvd_factorial (by omega) hj₂) (dvd_refl j)
    intro hpr
    rcases (Nat.dvd_prime hpr).mp hdvd with h | h <;> omega
  have vanish (n : ℕ) : N ≤ n → PowerSeries.coeff n F = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn' : n < N + d
      · simp [F, seed n hn hn']
      · have hc := congrArg (PowerSeries.coeff n) he
        rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
          Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_le hn)] at hc
        simp only [Polynomial.coeff_coe] at hc
        have hsum :
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Q.coeff p.1 * PowerSeries.coeff p.2 F =
              Q.coeff 0 * PowerSeries.coeff n F := by
          refine Finset.sum_eq_single (0,n) ?_ ?_
          · rintro ⟨i,j⟩ hij hne
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
            have hi : 0 < i := by
              by_contra h
              have hi : i = 0 := by omega
              have hj : j = n := by omega
              exact hne (Prod.ext hi hj)
            by_cases hd : d < i
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd, zero_mul]
            · rw [ih j (by omega) (by omega), mul_zero]
          · simp
        rw [hsum] at hc
        exact (mul_eq_zero.mp hc).resolve_left hQ
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes N
  have h := vanish p hp
  simp [F, hpr] at h
