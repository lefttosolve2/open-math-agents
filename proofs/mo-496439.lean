import OMAStatements.S_mo_496439

open OMA.S_mo_496439
open NumberField

theorem OMA.solution : type_of% @OMA.S_mo_496439.main := by
  intro K _ _ hdeg p hp q hq hqLies he hpe
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hPprime : P.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  haveI : P.IsPrime := hPprime
  haveI : Fact p.Prime := ⟨hp⟩
  have hPmax : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  haveI : P.IsMaximal := hPmax
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K) (p := P)
  have hqmem : q ∈ P.primesOver (𝓞 K) := ⟨hq, hqLies⟩
  have hterm : q.ramificationIdx ℤ * q.inertiaDeg ℤ ≤ 4 := by
    rw [← hdeg, ← RingOfIntegers.rank, ← hsum]
    exact Finset.single_le_sum (f := fun r : P.primesOver (𝓞 K) =>
      r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ)
      (by intro r _; exact Nat.zero_le _)
      (Finset.mem_univ (⟨q, hqmem⟩ : P.primesOver (𝓞 K)))
  have hfpos : 0 < q.inertiaDeg ℤ := Ideal.inertiaDeg_pos q ℤ
  have hele : q.ramificationIdx ℤ ≤ 4 := by
    calc
      q.ramificationIdx ℤ ≤ q.ramificationIdx ℤ * q.inertiaDeg ℤ := by
        exact Nat.le_mul_of_pos_right _ hfpos
      _ ≤ 4 := hterm
  have hp2 : 2 ≤ p := hp.two_le
  have hple : p ≤ 4 := by
    exact le_trans (Nat.le_of_dvd (by omega) hpe) hele
  clear hsum
  interval_cases p
  · exact Or.inl rfl
  · exact Or.inr rfl
  · norm_num at hp
