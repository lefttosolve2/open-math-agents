import OMAStatements.S_oeis_a386257
import Mathlib

/-!
OEIS A386257, assuming the generalized Bunyakovsky statement as given for the first part.

Write `p = 2 m + 1`; then `4 q = 21 p ^ 2 - 10 p - 99` means `q = 21 m ^ 2 + 16 m - 22`. The
polynomials `2 X + 1` and `21 X ^ 2 + 16 X - 22` are primitive and irreducible over the integers
(a rational root `t` of the second would give `(21 t + 8) ^ 2 = 526`, which is not a square), and
the products of their values at `0` and `1` are `-22` and `45`, which are coprime. This gives
infinitely many pairs. For the second part `p` is odd, the primes `5`, `p`, `q` are distinct, so
the sum is `25 + p ^ 2 + q ^ 2`, and with `p = 2 t + 1`
`5 p q + 25 + p ^ 2 + q ^ 2 = (q + 5 t + 2) ^ 2`.
-/

namespace OMA.A386257

open OMA.S_oeis_a386257 Polynomial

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

lemma irr_quad_root (a b c x y z : ℤ) (ha : a ≠ 0)
    (hroot : ∀ t : ℚ, (a : ℚ) * t ^ 2 + b * t + c ≠ 0) (hxyz : x * a + y * b + z * c = 1) :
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
      natDegree_quadratic ha]
    decide
  · intro t ht
    rw [Polynomial.IsRoot.def] at ht
    have ht' : (a : ℚ) * t ^ 2 + b * t + c = 0 := by simpa using ht
    exact hroot t ht'

lemma no_rat_sq (s : ℚ) : s ^ 2 ≠ 526 := by
  intro h
  have h1 : IsSquare ((526 : ℕ) : ℚ) := ⟨s, by rw [← sq]; exact_mod_cast h.symm⟩
  rw [Rat.isSquare_natCast_iff] at h1
  obtain ⟨r, hr⟩ := h1
  have hr23 : r ≤ 23 := by nlinarith
  interval_cases r <;> omega

lemma part1 (hB : GenBunyakovsky) :
    Set.Infinite {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧
      4 * (pq.2 : ℤ) = 21 * (pq.1 : ℤ) ^ 2 - 10 * pq.1 - 99} := by
  have h := hB 2 ![C 2 * X + C 1, C 21 * X ^ 2 + C 16 * X + C (-22)] ?_ ?_
  · have hinj : Function.Injective
        (fun m : ℕ => ((2 * m + 1, (21 * (m : ℤ) ^ 2 + 16 * m - 22).natAbs) : ℕ × ℕ)) := by
      intro a b hab
      have h1 : 2 * a + 1 = 2 * b + 1 := congrArg Prod.fst hab
      omega
    refine (h.image hinj.injOn).mono ?_
    rintro _ ⟨m, hm, rfl⟩
    have h1 : 0 < (C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]).eval (m : ℤ) ∧
        ((C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]).eval (m : ℤ)).natAbs.Prime := hm 1
    have ev : (C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]).eval (m : ℤ) =
        21 * (m : ℤ) ^ 2 + 16 * m - 22 := by
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      ring
    rw [ev] at h1
    refine ⟨prime_of_eval (g := C 2 * X + C 1) (v := 2 * m + 1) (by simp) (hm 0), h1.2, ?_⟩
    show 4 * (((21 * (m : ℤ) ^ 2 + 16 * m - 22).natAbs : ℕ) : ℤ) =
      21 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 - 10 * ((2 * m + 1 : ℕ) : ℤ) - 99
    rw [Int.natAbs_of_nonneg h1.1.le]
    push_cast
    ring
  · intro i
    fin_cases i
    · refine ⟨irr_lin 2 1 0 1 (by norm_num) (by norm_num), ?_⟩
      show 0 < (C 2 * X + C 1 : ℤ[X]).leadingCoeff
      rw [leadingCoeff_linear (by norm_num)]
      norm_num
    · refine ⟨irr_quad_root 21 16 (-22) (-3) 4 0 (by norm_num) ?_ (by norm_num), ?_⟩
      · intro t ht
        push_cast at ht
        apply no_rat_sq (21 * t + 8)
        linear_combination 21 * ht
      · show 0 < (C 21 * X ^ 2 + C 16 * X + C (-22) : ℤ[X]).leadingCoeff
        rw [leadingCoeff_quadratic (by norm_num)]
        norm_num
  · exact loc_two (fun m => ∏ i, (![C 2 * X + C 1, C 21 * X ^ 2 + C 16 * X + C (-22)] i :
      ℤ[X]).eval m) 0 1 22 45
      (by simp [Fin.prod_univ_succ]) (by simp [Fin.prod_univ_succ]) (by norm_num)

lemma sumSq_three (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp5 : p ≠ 5) (hq5 : q ≠ 5)
    (hpq : p ≠ q) : sumSqPrimeFactors (5 * p * q) = 25 + p ^ 2 + q ^ 2 := by
  unfold sumSqPrimeFactors
  have h5 : 5 * p ≠ 0 := mul_ne_zero (by norm_num) hp.ne_zero
  rw [Nat.primeFactors_mul h5 hq.ne_zero, Nat.primeFactors_mul (by norm_num) hp.ne_zero,
    Nat.prime_five.primeFactors, hp.primeFactors, hq.primeFactors,
    Nat.factorization_mul h5 hq.ne_zero, Nat.factorization_mul (by norm_num) hp.ne_zero,
    Nat.prime_five.factorization, hp.factorization, hq.factorization]
  rw [Finset.sum_union (by simp [hq5, hpq.symm]), Finset.sum_union (by simp [hp5.symm]),
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
  simp [hp5, hq5, hpq, hp5.symm, hq5.symm, hpq.symm]

lemma part2 (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : 4 * (q : ℤ) = 21 * (p : ℤ) ^ 2 - 10 * p - 99) : 5 * p * q ∈ S := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h
    omega
  obtain ⟨t, rfl⟩ := hp.odd_of_ne_two hp2
  have hq' : (q : ℤ) = 21 * (t : ℤ) ^ 2 + 16 * t - 22 := by
    push_cast at h
    linarith
  have hp5 : 2 * t + 1 ≠ 5 := by
    intro h5
    have ht : t = 2 := by omega
    subst ht
    have h94 : q = 94 := by
      have : (q : ℤ) = 94 := by
        rw [hq']
        norm_num
      exact_mod_cast this
    subst h94
    norm_num at hq
  have hq5 : q ≠ 5 := by
    rintro rfl
    push_cast at hq'
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · norm_num at hq'
    · have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
      nlinarith
  have hpq : 2 * t + 1 ≠ q := by
    intro hEq
    have hEq' : 2 * (t : ℤ) + 1 = q := by exact_mod_cast hEq
    rw [hq'] at hEq'
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · norm_num at hEq'
    · have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
      nlinarith
  refine ⟨Nat.mul_pos (Nat.mul_pos (by norm_num) hp.pos) hq.pos, ?_⟩
  rw [sumSq_three _ _ hp hq hp5 hq5 hpq]
  refine ⟨q + 5 * t + 2, ?_⟩
  zify
  linear_combination hq'

end OMA.A386257

open OMA.S_oeis_a386257 OMA.A386257 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386257.main := by
  exact ⟨part1, part2⟩
