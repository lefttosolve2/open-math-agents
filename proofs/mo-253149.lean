import OMAStatements.S_mo_253149
import Mathlib

open LaurentPolynomial

theorem OMA.unit253149 (f : LaurentPolynomial ℂ) (hf : IsUnit f) :
    ∃ (c : ℂ) (k : ℤ), c ≠ 0 ∧ f = C c * T k := by
  obtain ⟨g, hfg⟩ := hf.exists_right_inv
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow f
  obtain ⟨m, g', hg'⟩ := LaurentPolynomial.exists_T_pow g
  have hprod : f' * g' = Polynomial.X ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hf', hg', Polynomial.toLaurent_X_pow]
    calc f * T n * (g * T m) = (f * g) * (T n * T m) := by ring
      _ = T ((n : ℤ) + (m : ℤ)) := by rw [hfg, one_mul, T_add]
      _ = T ((n + m : ℕ) : ℤ) := by push_cast; rfl
  have hdvd : f' ∣ Polynomial.X ^ (n + m) := ⟨g', hprod.symm⟩
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X _).1 hdvd
  obtain ⟨u, hu⟩ := hi
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have hr0 : r ≠ 0 := hr.ne_zero
  have hfr : f' * Polynomial.C r = Polynomial.X ^ i := by
    rw [hru]
    exact hu
  have hf'' : f' = Polynomial.C r⁻¹ * Polynomial.X ^ i := by
    calc f' = f' * Polynomial.C r * Polynomial.C r⁻¹ := by
          rw [mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hr0, Polynomial.C_1, mul_one]
      _ = Polynomial.C r⁻¹ * Polynomial.X ^ i := by rw [hfr, mul_comm]
  refine ⟨r⁻¹, (i : ℤ) - n, inv_ne_zero hr0, ?_⟩
  have h1 : f = Polynomial.toLaurent f' * T (-(n : ℤ)) := by
    rw [hf', mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
  rw [h1, hf'', map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow, mul_assoc, ← T_add,
    sub_eq_add_neg]

theorem OMA.solution : type_of% @OMA.S_mo_253149.main := by
  constructor
  · refine ⟨T 1, isUnit_T 1, fun c h => ?_⟩
    have h1 := congrArg LaurentPolynomial.degree h
    rw [degree_T] at h1
    have h2 := degree_C_le c
    rw [← h1] at h2
    have h3 : (1 : ℤ) ≤ 0 := by exact_mod_cast h2
    omega
  · rintro f hf ⟨c, hc, hinv⟩
    obtain ⟨a, k, ha, rfl⟩ := OMA.unit253149 f hf
    rw [map_mul, invert_C, invert_T] at hinv
    have d1 : (C a * T (-k) : LaurentPolynomial ℂ).degree = ((-k : ℤ) : WithBot ℤ) :=
      degree_C_mul_T (-k) a ha
    have d2 : (C c * (C a * T k) : LaurentPolynomial ℂ).degree = ((k : ℤ) : WithBot ℤ) := by
      rw [← mul_assoc, ← map_mul]
      exact degree_C_mul_T k (c * a) (mul_ne_zero hc ha)
    rw [hinv, d2] at d1
    have hk : k = -k := by exact_mod_cast d1
    have hk0 : k = 0 := by omega
    refine ⟨a, ha, ?_⟩
    rw [hk0, T_zero, mul_one]
