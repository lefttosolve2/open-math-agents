import OMAStatements.S_oeis_a386915

namespace OMA.A386915Aux
open Polynomial

noncomputable def g1 : ℤ[X] := X
noncomputable def g2 : ℤ[X] := C 4 * X ^ 2 + C 6 * X + C 3

noncomputable def f1 : ℤ[X] := C 14 * X + C 3
noncomputable def f2 : ℤ[X] := C 28 * X ^ 2 + C 18 * X + C 3
noncomputable def f3 : ℤ[X] := C 7 * X + C 2
noncomputable def f4 : ℤ[X] := C 196 * X ^ 2 + C 154 * X + C 31

lemma relprime {a b : ℤ} (h : Int.gcd a b = 1) : IsRelPrime a b :=
  (Int.isCoprime_iff_gcd_eq_one.mpr h).isRelPrime

lemma prim_of {p : ℤ[X]} (i j : ℕ) (h : Int.gcd (p.coeff i) (p.coeff j) = 1) : p.IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h1 : r ∣ (Int.gcd (p.coeff i) (p.coeff j) : ℤ) := Int.dvd_coe_gcd (hr i) (hr j)
  rw [h] at h1
  exact isUnit_of_dvd_one (by exact_mod_cast h1)

lemma g1_irr : Irreducible g1 := by
  unfold g1
  exact Polynomial.prime_X.irreducible

lemma g2_irr : Irreducible g2 := by
  have hp : g2.IsPrimitive := prim_of 0 2 (by unfold g2; simp [coeff_X]; norm_num)
  rw [hp.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (g2.map (algebraMap ℤ ℚ)).natDegree = 2 := by
      unfold g2; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C,
        map_X]
      compute_degree!
    rw [h]; decide
  · intro x hx
    unfold g2 at hx
    simp only [IsRoot, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C,
      map_X, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
    norm_num at hx
    nlinarith [sq_nonneg (4 * x + 3)]

lemma lcg1 : 0 < g1.leadingCoeff := by
  unfold g1; simp

lemma lcg2 : 0 < g2.leadingCoeff := by
  unfold g2
  rw [leadingCoeff, show (C 4 * X ^ 2 + C 6 * X + C 3 : ℤ[X]).natDegree = 2 by compute_degree!]
  simp [coeff_X]

noncomputable def G : Fin 2 → ℤ[X] := ![g1, g2]

lemma evalG (m : ℤ) : ∏ i, (G i).eval m = m * (4 * m ^ 2 + 6 * m + 3) := by
  simp [G, Fin.prod_univ_two, g1, g2]

lemma local_ok_G : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (G i).eval m := by
  intro p hp
  by_cases h1 : (p : ℤ) ∣ ∏ i, (G i).eval 1
  · refine ⟨2, fun h2 => ?_⟩
    rw [evalG] at h1 h2
    norm_num at h1 h2
    have := Int.dvd_coe_gcd h1 h2
    norm_num at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast this))
  · exact ⟨1, h1⟩

lemma f1_irr : Irreducible f1 := by
  apply irreducible_of_degree_eq_one_of_isRelPrime_coeff
  · unfold f1; compute_degree!
  · unfold f1; simp only [coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero, coeff_X_one,
      coeff_C_succ]; norm_num; exact relprime (by norm_num)

lemma f2_irr : Irreducible f2 := by
  have hp : f2.IsPrimitive := prim_of 0 2 (by unfold f2; simp [coeff_X]; norm_num)
  rw [hp.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (f2.map (algebraMap ℤ ℚ)).natDegree = 2 := by
      unfold f2; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C,
        map_X]
      compute_degree!
    rw [h]; decide
  · intro x hx
    unfold f2 at hx
    simp only [IsRoot, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C,
      map_X, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
    norm_num at hx
    nlinarith [sq_nonneg (28 * x + 9)]

lemma f3_irr : Irreducible f3 := by
  apply irreducible_of_degree_eq_one_of_isRelPrime_coeff
  · unfold f3; compute_degree!
  · unfold f3; simp only [coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero, coeff_X_one,
      coeff_C_succ]; norm_num; exact relprime (by norm_num)

lemma f4_irr : Irreducible f4 := by
  have hp : f4.IsPrimitive := prim_of 0 2 (by unfold f4; simp [coeff_X]; norm_num)
  rw [hp.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (f4.map (algebraMap ℤ ℚ)).natDegree = 2 := by
      unfold f4; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C,
        map_X]
      compute_degree!
    rw [h]; decide
  · intro x hx
    unfold f4 at hx
    simp only [IsRoot, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C,
      map_X, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
    norm_num at hx
    nlinarith [sq_nonneg (28 * x + 11)]

lemma lcf1 : 0 < f1.leadingCoeff := by
  unfold f1; rw [leadingCoeff, show (C 14 * X + C 3 : ℤ[X]).natDegree = 1 by compute_degree!]
  simp

lemma lcf2 : 0 < f2.leadingCoeff := by
  unfold f2
  rw [leadingCoeff, show (C 28 * X ^ 2 + C 18 * X + C 3 : ℤ[X]).natDegree = 2 by compute_degree!]
  simp [coeff_X]

lemma lcf3 : 0 < f3.leadingCoeff := by
  unfold f3; rw [leadingCoeff, show (C 7 * X + C 2 : ℤ[X]).natDegree = 1 by compute_degree!]
  simp

lemma lcf4 : 0 < f4.leadingCoeff := by
  unfold f4
  rw [leadingCoeff, show (C 196 * X ^ 2 + C 154 * X + C 31 : ℤ[X]).natDegree = 2 by
    compute_degree!]
  simp [coeff_X]

noncomputable def F : Fin 4 → ℤ[X] := ![f1, f2, f3, f4]

lemma evalF (m : ℤ) : ∏ i, (F i).eval m =
    (14 * m + 3) * (28 * m ^ 2 + 18 * m + 3) * (7 * m + 2) * (196 * m ^ 2 + 154 * m + 31) := by
  simp [F, Fin.prod_univ_four, f1, f2, f3, f4]
  try ring

lemma local_ok_F : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (F i).eval m := by
  intro p hp
  by_cases h0 : (p : ℤ) ∣ ∏ i, (F i).eval 0
  · refine ⟨-1, fun h1 => ?_⟩
    rw [evalF] at h0 h1
    norm_num at h0 h1
    have := Int.dvd_coe_gcd h0 h1
    norm_num at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast this))
  · exact ⟨0, h0⟩

lemma triprime_of_mul {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) :
    (a * (b * c)).primeFactorsList.length = 3 := by
  rw [(Nat.perm_primeFactorsList_mul ha.ne_zero (Nat.mul_ne_zero hb.ne_zero hc.ne_zero)).length_eq,
    List.length_append,
    (Nat.perm_primeFactorsList_mul hb.ne_zero hc.ne_zero).length_eq,
    List.length_append,
    Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb, Nat.primeFactorsList_prime hc]
  rfl

end OMA.A386915Aux

open OMA.S_oeis_a386915 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386915.main := by
  intro H
  have hP : Set.Infinite {p : ℕ | p.Prime ∧ (4 * p ^ 2 + 6 * p + 3).Prime} := by
    have hI := H 2 OMA.A386915Aux.G (by
      intro i
      fin_cases i
      · exact ⟨OMA.A386915Aux.g1_irr, OMA.A386915Aux.lcg1⟩
      · exact ⟨OMA.A386915Aux.g2_irr, OMA.A386915Aux.lcg2⟩) OMA.A386915Aux.local_ok_G
    apply hI.mono
    intro m hm
    have h1 := (hm 0).2
    have h2 := (hm 1).2
    simp [OMA.A386915Aux.G, OMA.A386915Aux.g1, OMA.A386915Aux.g2] at h1 h2
    refine ⟨?_, ?_⟩
    · exact h1
    · convert h2 using 1
      zify; rw [abs_of_nonneg (by positivity)]
  have hJ : Set.Infinite {j : ℕ | (14 * j + 3).Prime ∧ (28 * j ^ 2 + 18 * j + 3).Prime ∧
      (7 * j + 2).Prime ∧ (196 * j ^ 2 + 154 * j + 31).Prime} := by
    have hI := H 4 OMA.A386915Aux.F (by
      intro i
      fin_cases i
      · exact ⟨OMA.A386915Aux.f1_irr, OMA.A386915Aux.lcf1⟩
      · exact ⟨OMA.A386915Aux.f2_irr, OMA.A386915Aux.lcf2⟩
      · exact ⟨OMA.A386915Aux.f3_irr, OMA.A386915Aux.lcf3⟩
      · exact ⟨OMA.A386915Aux.f4_irr, OMA.A386915Aux.lcf4⟩) OMA.A386915Aux.local_ok_F
    apply hI.mono
    intro m hm
    have h1 := (hm 0).2
    have h2 := (hm 1).2
    have h3 := (hm 2).2
    have h4 := (hm 3).2
    simp [OMA.A386915Aux.F, OMA.A386915Aux.f1, OMA.A386915Aux.f2, OMA.A386915Aux.f3,
      OMA.A386915Aux.f4] at h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert h1 using 1; omega
    · convert h2 using 1
      zify; rw [abs_of_nonneg (by positivity)]
    · convert h3 using 1; omega
    · convert h4 using 1
      zify; rw [abs_of_nonneg (by positivity)]
  refine ⟨hP, hJ, ?_⟩
  have hinj : Set.InjOn (fun j : ℕ => 14 * j + 4)
      {j : ℕ | (14 * j + 3).Prime ∧ (28 * j ^ 2 + 18 * j + 3).Prime ∧
        (7 * j + 2).Prime ∧ (196 * j ^ 2 + 154 * j + 31).Prime} := by
    intro a _ b _ hab; simp only at hab; omega
  apply (hJ.image hinj).mono
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨p1, p2, p3, p4⟩ := hj
  have e1 : (14 * j + 4) ^ 3 - 1 = 7 * ((14 * j + 3) * (28 * j ^ 2 + 18 * j + 3)) := by
    have : (14 * j + 4) ^ 3 = 7 * ((14 * j + 3) * (28 * j ^ 2 + 18 * j + 3)) + 1 := by ring
    omega
  have e2 : (14 * j + 4 + 1) ^ 3 - 1 = 2 * ((7 * j + 2) * (196 * j ^ 2 + 154 * j + 31)) := by
    have : (14 * j + 4 + 1) ^ 3 = 2 * ((7 * j + 2) * (196 * j ^ 2 + 154 * j + 31)) + 1 := by ring
    omega
  exact ⟨by rw [InSeq, e1]; exact OMA.A386915Aux.triprime_of_mul (by norm_num) p1 p2,
    by rw [InSeq, e2]; exact OMA.A386915Aux.triprime_of_mul (by norm_num) p3 p4⟩
