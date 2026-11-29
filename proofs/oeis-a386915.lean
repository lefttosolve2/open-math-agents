import OMAStatements.S_oeis_a386915
import Mathlib

/-!
OEIS A386915, assuming the generalized Bunyakovsky statement as given.

Each polynomial used is primitive and irreducible over the integers (linear, or quadratic with
negative discriminant) with positive leading coefficient, and the products of their values at two
integer points are coprime, so no prime divides all values. For the first set take `X` and
`4 X ^ 2 + 6 X + 3`. For the second take `14 X + 3`, `28 X ^ 2 + 18 X + 3`, `7 X + 2` and
`196 X ^ 2 + 154 X + 31`. For the third put `k = 14 j + 4` with `j` in the second set: then
`k ^ 3 - 1 = (14 j + 3) * 7 * (28 j ^ 2 + 18 j + 3)` and
`(k + 1) ^ 3 - 1 = 2 * (7 j + 2) * (196 j ^ 2 + 154 j + 31)` are products of three primes.
-/

namespace OMA.A386915

open OMA.S_oeis_a386915 Polynomial

lemma irr_lin (a b x y : ℤ) (ha : a ≠ 0) (hxy : x * a + y * b = 1) :
    Irreducible (C a * X + C b : ℤ[X]) := by
  have hprim : (C a * X + C b : ℤ[X]).IsPrimitive := by
    intro r hr
    have h0 : r ∣ b := by
      have := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 0
      simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C] at this
      norm_num at this
      exact this
    have h1 : r ∣ a := by
      have := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 1
      simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C] at this
      norm_num at this
      exact this
    have h2 : r ∣ x * a + y * b := dvd_add (Dvd.dvd.mul_left h1 x) (Dvd.dvd.mul_left h0 y)
    rw [hxy] at h2
    exact isUnit_of_dvd_one h2
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  apply Polynomial.irreducible_of_degree_eq_one
  rw [Polynomial.degree_map_eq_of_injective (RingHom.injective_int _)]
  exact Polynomial.degree_linear ha

lemma irr_quad (a b c x y z : ℤ) (ha : 0 < a) (hD : b ^ 2 < 4 * a * c)
    (hxyz : x * a + y * b + z * c = 1) :
    Irreducible (C a * X ^ 2 + C b * X + C c : ℤ[X]) := by
  have hprim : (C a * X ^ 2 + C b * X + C c : ℤ[X]).IsPrimitive := by
    intro r hr
    have h0 : r ∣ c := by
      have := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 0
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
      norm_num at this
      exact this
    have h1 : r ∣ b := by
      have := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 1
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
      norm_num at this
      exact this
    have h2 : r ∣ a := by
      have := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 2
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
      norm_num at this
      exact this
    have h3 : r ∣ x * a + y * b + z * c :=
      dvd_add (dvd_add (Dvd.dvd.mul_left h2 x) (Dvd.dvd.mul_left h1 y)) (Dvd.dvd.mul_left h0 z)
    rw [hxyz] at h3
    exact isUnit_of_dvd_one h3
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      natDegree_quadratic ha.ne']
    decide
  · intro t ht
    rw [Polynomial.IsRoot.def] at ht
    have ht' : (a : ℚ) * t ^ 2 + b * t + c = 0 := by simpa using ht
    have hD' : ((b : ℚ)) ^ 2 < 4 * a * c := by exact_mod_cast hD
    have key : (2 * (a : ℚ) * t + b) ^ 2 = b ^ 2 - 4 * a * c := by
      linear_combination 4 * (a : ℚ) * ht'
    have h4 := sq_nonneg (2 * (a : ℚ) * t + b)
    rw [key] at h4
    linarith

lemma loc_two (F : ℤ → ℤ) (m0 m1 : ℤ) (N0 N1 : ℕ) (h0 : (F m0).natAbs = N0)
    (h1 : (F m1).natAbs = N1) (hc : Nat.Coprime N0 N1) :
    ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ F m := by
  intro p hp
  by_cases h : (p : ℤ) ∣ F m0
  · refine ⟨m1, fun h' => ?_⟩
    have a0 : p ∣ N0 := by
      rw [← h0]
      exact Int.natCast_dvd.1 h
    have a1 : p ∣ N1 := by
      rw [← h1]
      exact Int.natCast_dvd.1 h'
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc a0 a1)
  · exact ⟨m0, h⟩

lemma prime_of_eval {g : ℤ[X]} {m v : ℕ} (e : g.eval (m : ℤ) = (v : ℤ))
    (h : 0 < g.eval (m : ℤ) ∧ (g.eval (m : ℤ)).natAbs.Prime) : v.Prime := by
  rw [e, Int.natAbs_natCast] at h
  exact h.2

lemma factors_three (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (p * q * r).primeFactorsList.length = 3 := by
  have h1 : (p * q).primeFactorsList.Perm (p.primeFactorsList ++ q.primeFactorsList) :=
    Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
  have h2 : (p * q * r).primeFactorsList.Perm ((p * q).primeFactorsList ++ r.primeFactorsList) :=
    Nat.perm_primeFactorsList_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at h1
  rw [Nat.primeFactorsList_prime hr] at h2
  rw [(h2.trans (h1.append_right [r])).length_eq]
  rfl

lemma part1 (hB : GenBunyakovsky) :
    Set.Infinite {p : ℕ | p.Prime ∧ (4 * p ^ 2 + 6 * p + 3).Prime} := by
  have h := hB 2 ![X, C 4 * X ^ 2 + C 6 * X + C 3] ?_ ?_
  · refine h.mono ?_
    intro m hm
    exact ⟨prime_of_eval (g := X) (v := m) (by simp) (hm 0),
      prime_of_eval (g := C 4 * X ^ 2 + C 6 * X + C 3) (v := 4 * m ^ 2 + 6 * m + 3) (by simp)
        (hm 1)⟩
  · intro i
    fin_cases i
    · exact ⟨irreducible_X, by simp⟩
    · refine ⟨irr_quad 4 6 3 1 0 (-1) (by norm_num) (by norm_num) (by norm_num), ?_⟩
      show 0 < (C 4 * X ^ 2 + C 6 * X + C 3 : ℤ[X]).leadingCoeff
      rw [leadingCoeff_quadratic (by norm_num)]
      norm_num
  · exact loc_two (fun m => ∏ i, (![X, C 4 * X ^ 2 + C 6 * X + C 3] i : ℤ[X]).eval m) (-1) (-1)
      1 1 (by simp [Fin.prod_univ_succ]) (by simp [Fin.prod_univ_succ]) (by norm_num)

lemma part2 (hB : GenBunyakovsky) :
    Set.Infinite {j : ℕ | (14 * j + 3).Prime ∧ (28 * j ^ 2 + 18 * j + 3).Prime ∧
      (7 * j + 2).Prime ∧ (196 * j ^ 2 + 154 * j + 31).Prime} := by
  have h := hB 4 ![C 14 * X + C 3, C 28 * X ^ 2 + C 18 * X + C 3, C 7 * X + C 2,
    C 196 * X ^ 2 + C 154 * X + C 31] ?_ ?_
  · refine h.mono ?_
    intro m hm
    exact ⟨prime_of_eval (g := C 14 * X + C 3) (v := 14 * m + 3) (by simp) (hm 0),
      prime_of_eval (g := C 28 * X ^ 2 + C 18 * X + C 3) (v := 28 * m ^ 2 + 18 * m + 3)
        (by simp) (hm 1),
      prime_of_eval (g := C 7 * X + C 2) (v := 7 * m + 2) (by simp) (hm 2),
      prime_of_eval (g := C 196 * X ^ 2 + C 154 * X + C 31)
        (v := 196 * m ^ 2 + 154 * m + 31) (by simp) (hm 3)⟩
  · intro i
    fin_cases i
    · refine ⟨irr_lin 14 3 (-1) 5 (by norm_num) (by norm_num), ?_⟩
      show 0 < (C 14 * X + C 3 : ℤ[X]).leadingCoeff
      rw [leadingCoeff_linear (by norm_num)]
      norm_num
    · refine ⟨irr_quad 28 18 3 1 0 (-9) (by norm_num) (by norm_num) (by norm_num), ?_⟩
      show 0 < (C 28 * X ^ 2 + C 18 * X + C 3 : ℤ[X]).leadingCoeff
      rw [leadingCoeff_quadratic (by norm_num)]
      norm_num
    · refine ⟨irr_lin 7 2 1 (-3) (by norm_num) (by norm_num), ?_⟩
      show 0 < (C 7 * X + C 2 : ℤ[X]).leadingCoeff
      rw [leadingCoeff_linear (by norm_num)]
      norm_num
    · refine ⟨irr_quad 196 154 31 (-3) 0 19 (by norm_num) (by norm_num) (by norm_num), ?_⟩
      show 0 < (C 196 * X ^ 2 + C 154 * X + C 31 : ℤ[X]).leadingCoeff
      rw [leadingCoeff_quadratic (by norm_num)]
      norm_num
  · exact loc_two (fun m => ∏ i, (![C 14 * X + C 3, C 28 * X ^ 2 + C 18 * X + C 3, C 7 * X + C 2,
      C 196 * X ^ 2 + C 154 * X + C 31] i : ℤ[X]).eval m) 0 (-1) 558 52195
      (by simp [Fin.prod_univ_succ]) (by simp [Fin.prod_univ_succ]) (by norm_num)

lemma part3 (hB : GenBunyakovsky) : Set.Infinite {k : ℕ | InSeq k ∧ InSeq (k + 1)} := by
  have hinj : Set.InjOn (fun j : ℕ => 14 * j + 4)
      {j : ℕ | (14 * j + 3).Prime ∧ (28 * j ^ 2 + 18 * j + 3).Prime ∧
        (7 * j + 2).Prime ∧ (196 * j ^ 2 + 154 * j + 31).Prime} := by
    intro a _ b _ hab
    have hab' : 14 * a + 4 = 14 * b + 4 := hab
    omega
  refine ((part2 hB).image hinj).mono ?_
  rintro _ ⟨j, ⟨h1, h2, h3, h4⟩, rfl⟩
  have e1 : (14 * j + 4) ^ 3 - 1 = (14 * j + 3) * 7 * (28 * j ^ 2 + 18 * j + 3) := by
    apply Nat.sub_eq_of_eq_add
    ring
  have e2 : (14 * j + 4 + 1) ^ 3 - 1 = 2 * (7 * j + 2) * (196 * j ^ 2 + 154 * j + 31) := by
    apply Nat.sub_eq_of_eq_add
    ring
  refine ⟨?_, ?_⟩
  · show ((14 * j + 4) ^ 3 - 1).primeFactorsList.length = 3
    rw [e1]
    exact factors_three _ _ _ h1 (by norm_num) h2
  · show ((14 * j + 4 + 1) ^ 3 - 1).primeFactorsList.length = 3
    rw [e2]
    exact factors_three _ _ _ Nat.prime_two h3 h4

end OMA.A386915

open OMA.S_oeis_a386915 OMA.A386915 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386915.main := by
  intro hB
  exact ⟨part1 hB, part2 hB, part3 hB⟩
