import OMAStatements.S_oeis_a157489

/-! We use Robert Israel's progression construction with the two fixed
factors 3^4 and 7^4. The products of the linear forms at 0 and 1 are
coprime, giving a short certificate of admissibility. -/

open OMA.S_oeis_a157489 ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_oeis_a157489.main := by
  intro dickson
  let slopes : Fin 2 → ℤ := ![2401, 81]
  let shifts : Fin 2 → ℤ := ![652, 22]
  have positive (i : Fin 2) : 1 ≤ slopes i := by fin_cases i <;> decide
  have admissible (p : ℕ) (hp : p.Prime) :
      ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (slopes i * m + shifts i) := by
    by_contra! h
    have h0 : (p : ℤ) ∣ (14344 : ℤ) := by
      simpa [slopes, shifts, Fin.prod_univ_two] using h 0
    have h1 : (p : ℤ) ∣ (314459 : ℤ) := by
      simpa [slopes, shifts, Fin.prod_univ_two] using h 1
    have d := Nat.dvd_gcd (show p ∣ 14344 by exact_mod_cast h0)
      (show p ∣ 314459 by exact_mod_cast h1)
    exact hp.not_dvd_one (by simpa using d)
  have many := dickson 2 slopes shifts positive admissible
  apply Set.infinite_iff_exists_gt.mpr
  intro bound
  obtain ⟨m, hm, hbound⟩ := many.exists_gt bound
  have first : (2401*m + 652).Prime := by
    have hp := (hm 0).2
    change ((2401 : ℤ) * m + 652).natAbs.Prime at hp
    have cast : ((2401*m + 652 : ℕ) : ℤ) = 2401 * (m : ℤ) + 652 := by push_cast; rfl
    simpa only [← cast, Int.natAbs_natCast] using hp
  have second : (81*m + 22).Prime := by
    have hp := (hm 1).2
    change ((81 : ℤ) * m + 22).natAbs.Prime at hp
    have cast : ((81*m + 22 : ℕ) : ℤ) = 81 * (m : ℤ) + 22 := by push_cast; rfl
    simpa only [← cast, Int.natAbs_natCast] using hp
  refine ⟨194481*m + 52817, ?_, by omega⟩
  refine ⟨by omega, ?_, ?_⟩
  · rw [show 194481*m + 52817 - 5 = 3^4 * (2401*m + 652) by omega,
      cardFactors_mul (by decide) first.ne_zero, cardFactors_apply_prime_pow Nat.prime_three,
      cardFactors_apply_prime first]
  · rw [show 194481*m + 52817 + 5 = 7^4 * (81*m + 22) by omega,
      cardFactors_mul (by decide) second.ne_zero, cardFactors_apply_prime_pow (by decide : Nat.Prime 7),
      cardFactors_apply_prime second]
