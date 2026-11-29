import OMAStatements.S_oeis_a192240

open Polynomial

private lemma monic_fib_poly : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!

private lemma degree_fib_poly : (X ^ 2 - X - 1 : ℤ[X]).degree = 2 := by compute_degree!

private lemma degree_linear_lt_two (c0 c1 : ℤ) :
    (C c0 + C c1 * X : ℤ[X]).degree < 2 := by
  rw [add_comm]; exact degree_linear_le.trans_lt (by decide)

private lemma dvd_X_sub_one_pow (i : ℕ) :
    (X ^ 2 - X - 1 : ℤ[X]) ∣
      (X - 1 : ℤ[X]) ^ i -
        (C ((-1 : ℤ) ^ i * (Nat.fib (i + 1) : ℤ)) +
          C ((-1 : ℤ) ^ (i + 1) * (Nat.fib i : ℤ)) * X) := by
  induction i with
  | zero =>
    simp [Nat.fib]
  | succ i ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q * (X - 1) + C ((-1 : ℤ) ^ (i + 1) * (Nat.fib i : ℤ)), ?_⟩
    have hpow : (X - 1 : ℤ[X]) ^ (i + 1) = (X - 1 : ℤ[X]) ^ i * (X - 1) := pow_succ _ _
    have hsub : (X - 1 : ℤ[X]) ^ i =
        (X ^ 2 - X - 1 : ℤ[X]) * q +
          (C ((-1 : ℤ) ^ i * (Nat.fib (i + 1) : ℤ)) +
            C ((-1 : ℤ) ^ (i + 1) * (Nat.fib i : ℤ)) * X) := by
      linear_combination hq
    have hfib : (Nat.fib (i + 2) : ℤ) = (Nat.fib i : ℤ) + (Nat.fib (i + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two
    rw [hpow, hsub]
    simp only [hfib, map_add, map_mul, map_pow, map_neg, map_one,
      pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a192240.main := by
  intro n
  unfold OMA.S_oeis_a192240.a
  set d : ℤ[X] := X ^ 2 - X - 1
  set c0 : ℤ := ∑ i ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ i * (Nat.fib (i + 1) : ℤ) * (n.choose i : ℤ) * 4 ^ (n - i)
  set c1 : ℤ := ∑ i ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (i + 1) * (Nat.fib i : ℤ) * (n.choose i : ℤ) * 4 ^ (n - i)
  have hdvd : d ∣ (X + 3 : ℤ[X]) ^ n - (C c0 + C c1 * X) := by
    have hadd : (X + 3 : ℤ[X]) = (X - 1 : ℤ[X]) + 4 := by ring
    rw [hadd, add_pow]
    have hR : C c0 + C c1 * X =
        ∑ i ∈ Finset.range (n + 1),
          (C ((-1 : ℤ) ^ i * (Nat.fib (i + 1) : ℤ)) +
            C ((-1 : ℤ) ^ (i + 1) * (Nat.fib i : ℤ)) * X) *
            (4 : ℤ[X]) ^ (n - i) * (n.choose i : ℤ[X]) := by
      simp only [c0, c1, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul, map_pow, map_natCast, map_neg, map_one, map_ofNat]
      ring
    rw [hR, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    simp only [mul_assoc, ← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_X_sub_one_pow i) _
  rcases hdvd with ⟨q, hq⟩
  have hmod : ((X + 3 : ℤ[X]) ^ n) %ₘ d = C c0 + C c1 * X := by
    have hsplit : (X + 3 : ℤ[X]) ^ n = (C c0 + C c1 * X) + d * q := by
      linear_combination hq
    rw [hsplit, Polynomial.add_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd monic_fib_poly).2 (dvd_mul_right d q), add_zero]
    rw [Polynomial.modByMonic_eq_self_iff monic_fib_poly]
    rw [degree_fib_poly]
    exact degree_linear_lt_two c0 c1
  rw [hmod]
  simp
