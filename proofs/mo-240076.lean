import OMAStatements.S_mo_240076

-- Problem: mo-240076
-- Eisenstein at 2: X^4 + (4k+2) is irreducible for every k, giving the distinct invariant pairs (12(4k+2), 0).

open OMA.S_mo_240076

theorem mainProof : Set.Infinite {AB : ℤ × ℤ | ∃ a b c d e : ℤ, a ≠ 0 ∧
    Irreducible (Polynomial.C a * Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 3
      + Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X
      + Polynomial.C e : Polynomial ℤ) ∧
    12 * a * e - 3 * b * d + c ^ 2 = AB.1 ∧
    72 * a * c * e + 9 * b * c * d - 27 * a * d ^ 2 - 27 * e * b ^ 2 - 2 * c ^ 3 = AB.2} := by
  open Polynomial in
  have hirr : ∀ k : ℕ, Irreducible (X ^ 4 + C (4 * (k : ℤ) + 2) : ℤ[X]) := by
    intro k
    set e : ℤ := 4 * (k : ℤ) + 2 with he
    have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
    have hdeg : (X ^ 4 + C e : ℤ[X]).degree = 4 := by
      rw [degree_X_pow_add_C (by norm_num)]; rfl
    have hmon : (X ^ 4 + C e : ℤ[X]).Monic := monic_X_pow_add_C e (by norm_num)
    apply irreducible_of_eisenstein_criterion hP
    · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · intro n hn
      rw [hdeg] at hn
      have hn4 : n < 4 := by exact_mod_cast hn
      rw [coeff_add, coeff_X_pow, coeff_C, Ideal.mem_span_singleton]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [if_neg (by norm_num), if_pos rfl, zero_add, he]; exact ⟨2 * (k : ℤ) + 1, by ring⟩
      · rw [if_neg (by omega), if_neg (by omega)]; simp
    · rw [hdeg]; norm_num
    · rw [coeff_add, coeff_X_pow, coeff_C, if_neg (by norm_num), if_pos rfl, zero_add,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rintro ⟨m, hm⟩
      omega
    · exact hmon.isPrimitive
  have hmem : ∀ k : ℕ, ((12 * (4 * (k : ℤ) + 2), (0 : ℤ)) : ℤ × ℤ) ∈ {AB : ℤ × ℤ | ∃ a b c d e : ℤ, a ≠ 0 ∧
      Irreducible (Polynomial.C a * Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 3
        + Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X
        + Polynomial.C e : Polynomial ℤ) ∧
      12 * a * e - 3 * b * d + c ^ 2 = AB.1 ∧
      72 * a * c * e + 9 * b * c * d - 27 * a * d ^ 2 - 27 * e * b ^ 2 - 2 * c ^ 3 = AB.2} := by
    intro k
    refine ⟨1, 0, 0, 0, 4 * (k : ℤ) + 2, one_ne_zero, ?_, by ring, by ring⟩
    simpa using hirr k
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((12 * (4 * (k : ℤ) + 2), (0 : ℤ)) : ℤ × ℤ)) ?_ hmem
  intro k l h
  simp only [Prod.mk.injEq] at h
  omega

theorem OMA.solution : type_of% @OMA.S_mo_240076.main := mainProof
