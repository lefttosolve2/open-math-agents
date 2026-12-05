import OMAStatements.S_mo_151489

open scoped PowerSeries Nat

theorem OMA.solution : type_of% @OMA.S_mo_151489.main := by
  dsimp only
  rintro ⟨P, Q, hQ, h⟩
  let m := P.natDegree + Q.natDegree + 2
  have hPm : P.natDegree ≤ m := by dsimp [m]; omega
  have hQm : Q.natDegree + 2 ≤ m := by dsimp [m]; omega
  have hfac : m ≤ m ! := Nat.self_le_factorial m
  let a := m ! + 2
  have hex : ∃ p, a ≤ p ∧ p.Prime := Nat.exists_infinite_primes a
  let p := Nat.find hex
  have hp : p.Prime := (Nat.find_spec hex).2
  have hap : a ≤ p := (Nat.find_spec hex).1
  have hgap (j : ℕ) (hlo : a ≤ j) (hhi : j ≤ m ! + m) : ¬ j.Prime := by
    intro hj
    let t := j - Nat.factorial m
    have ht : 2 ≤ t := by dsimp [a] at hlo; dsimp [t]; omega
    have htm : t ≤ m := by dsimp [t]; omega
    have hjt : m ! + t = j := by dsimp [a] at hlo; dsimp [t]; omega
    have hd : t ∣ j := hjt ▸ Nat.dvd_add (Nat.dvd_factorial (by omega) htm) dvd_rfl
    have he := (Nat.dvd_prime_two_le hj ht).mp hd
    have := Nat.factorial_pos m
    omega
  have hlarge : m ! + m < p := by
    by_contra! hp'
    exact hgap p hap hp' hp
  have H := congrArg (PowerSeries.coeff p) h
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    PowerSeries.coeff_mul] at H
  have hterm :
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal p,
        PowerSeries.coeff ij.1 (Q : ℂ⟦X⟧) *
          PowerSeries.coeff ij.2 (PowerSeries.mk fun n => if n.Prime then 1 else 0)) = Q.coeff 0 := by
    rw [Finset.sum_eq_single (0, p)]
    · simp [PowerSeries.coeff_mk, hp]
    · rintro ⟨i, j⟩ hij hne
      have hij' : i + j = p := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hi : 0 < i := by
        by_contra! hf
        have hh : i = 0 := by omega
        subst i
        have : j = p := by omega
        exact hne (by simp [this])
      rw [Polynomial.coeff_coe, PowerSeries.coeff_mk]
      by_cases hd : Q.natDegree < i
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hd]
      · have haj : a ≤ j := by dsimp [a]; omega
        have hjp : j < p := by omega
        have hj : ¬ j.Prime := fun h => (Nat.find_min hex hjp) ⟨haj, h⟩
        simp [hj]
    · simp
  exact hQ (hterm.symm.trans H)
