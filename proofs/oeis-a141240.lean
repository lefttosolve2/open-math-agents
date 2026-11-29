import OMAStatements.S_oeis_a141240

-- Problem: A141240, under Bunyakovsky's conjecture every P(n) has some k >= 1 with k P (k P - 1) - 1 prime.
-- Credit: @ReSparkOS
-- For P >= 2 the polynomial P^2 X^2 - P X - 1 has discriminant 5 P^2, not a square, and is primitive (constant
-- term -1), so it is irreducible over Z (Gauss's lemma and no rational root); its value at 0 is -1, so no prime
-- divides all its values. Bunyakovsky gives m >= 1 with P^2 m^2 - P m - 1 = g P m prime. By induction every P(n) is
-- at least 2: P(0) = 31 and P(n + 1) = g (P n) (leastK (P n)) is a prime, since leastK picks a k with g prime.

namespace OMA.A141240Proof

open Polynomial

theorem quad_irred (a b c : ℤ) (ha : a ≠ 0) (hprim : (C a * X ^ 2 + C b * X + C c : ℤ[X]).IsPrimitive)
    (hdisc : ¬ IsSquare (b ^ 2 - 4 * a * c)) : Irreducible (C a * X ^ 2 + C b * X + C c : ℤ[X]) := by
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hmap : (C a * X ^ 2 + C b * X + C c : ℤ[X]).map (Int.castRingHom ℚ) =
      C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ) := by
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  rw [hmap]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_quadratic (by exact_mod_cast ha)]
    simp
  · intro x hx
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
    apply hdisc
    have hs : IsSquare (((b ^ 2 - 4 * a * c : ℤ)) : ℚ) :=
      ⟨2 * a * x + b, by push_cast; linear_combination (-(4 : ℚ) * a) * hx⟩
    exact Rat.isSquare_intCast_iff.mp hs

theorem not_sq_five_mul (P : ℕ) (hP : 1 ≤ P) : ¬ IsSquare (((P : ℤ) ^ 2) - 4 * ((P : ℤ) ^ 2) * (-1)) := by
  rintro ⟨r, hr⟩
  have hP0 : ((P : ℚ)) ≠ 0 := by exact_mod_cast (show P ≠ 0 by omega)
  have h5 : IsSquare ((5 : ℤ) : ℚ) := by
    refine ⟨(r : ℚ) / P, ?_⟩
    have hq : ((r : ℚ)) * r = 5 * ((P : ℚ)) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ℚ)) hr
      push_cast at this
      linarith
    field_simp
    push_cast
    linarith
  have h5' : IsSquare (5 : ℤ) := Rat.isSquare_intCast_iff.mp h5
  obtain ⟨s, hs⟩ := h5'
  have h1 : s ≤ 2 := by nlinarith
  have h2 : -2 ≤ s := by nlinarith
  interval_cases s <;> omega

theorem g_cast (P m : ℕ) (h : 2 ≤ m * P) :
    ((OMA.S_oeis_a141240.g P m : ℕ) : ℤ) = ((P : ℤ) ^ 2) * (m : ℤ) ^ 2 + (-(P : ℤ)) * m + (-1) := by
  unfold OMA.S_oeis_a141240.g
  have h1 : 1 ≤ m * P - 1 := by omega
  have h2 : 1 ≤ m * P * (m * P - 1) := by nlinarith
  rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m * P)]
  push_cast
  ring

theorem exists_k (hB : OMA.S_oeis_a141240.Bunyakovsky) (P : ℕ) (hP : 2 ≤ P) :
    ∃ k : ℕ, 1 ≤ k ∧ (OMA.S_oeis_a141240.g P k).Prime := by
  have hprim : (C ((P : ℤ) ^ 2) * X ^ 2 + C (-(P : ℤ)) * X + C (-1) : ℤ[X]).IsPrimitive := by
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h0 := hr 0
    simp at h0
    exact isUnit_of_dvd_one (by simpa using h0)
  have hP2 : ((P : ℤ) ^ 2) ≠ 0 := by positivity
  have hirr := quad_irred ((P : ℤ) ^ 2) (-(P : ℤ)) (-1) hP2 hprim (by
    have := not_sq_five_mul P (by omega)
    intro h; apply this; convert h using 1; ring)
  have hdeg : (C ((P : ℤ) ^ 2) * X ^ 2 + C (-(P : ℤ)) * X + C (-1) : ℤ[X]).natDegree = 2 :=
    natDegree_quadratic hP2
  have hlc : (C ((P : ℤ) ^ 2) * X ^ 2 + C (-(P : ℤ)) * X + C (-1) : ℤ[X]).leadingCoeff = (P : ℤ) ^ 2 :=
    leadingCoeff_quadratic hP2
  have hinf := hB _ (by rw [hdeg]; norm_num) (by rw [hlc]; positivity) hirr (fun p hp => ⟨0, by
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    norm_num
    intro h
    have h' : p ∣ 1 := by exact_mod_cast h
    exact hp.ne_one (Nat.dvd_one.mp h')⟩)
  obtain ⟨m, hm, hm0⟩ := hinf.exists_gt 0
  refine ⟨m, hm0, ?_⟩
  simp only [Set.mem_setOf_eq, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hm
  have hmP : 2 ≤ m * P := by nlinarith
  rw [← g_cast P m hmP, Int.natAbs_natCast] at hm
  exact hm

theorem P_ge_two (hB : OMA.S_oeis_a141240.Bunyakovsky) : ∀ n, 2 ≤ OMA.S_oeis_a141240.P n := by
  intro n
  induction n with
  | zero => simp [OMA.S_oeis_a141240.P]
  | succ n ih =>
    obtain ⟨k, hk1, hkp⟩ := exists_k hB _ ih
    have hne : {k : ℕ | 1 ≤ k ∧ (OMA.S_oeis_a141240.g (OMA.S_oeis_a141240.P n) k).Prime}.Nonempty :=
      ⟨k, hk1, hkp⟩
    have hmem := Nat.sInf_mem hne
    rw [OMA.S_oeis_a141240.P]
    exact hmem.2.two_le

end OMA.A141240Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a141240.main := by
  intro hB n
  exact OMA.A141240Proof.exists_k hB _ (OMA.A141240Proof.P_ge_two hB n)
