import OMAStatements.S_mo_390325
import Mathlib

/-!
(1) is arithmetic. (2) by case analysis on the ifs: jetLen is at most 2 unless a = b = c = 0.
(3) The coefficients of degree 0, 1, 2 of the product vanish; with a + b and a' + b' nonzero
this forces a = a' = 0, then b * b' = 0, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_390325.main := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro l hl
    simp only [OMA.S_mo_390325.jetLen]
    split_ifs <;> simp_all
  · rintro ⟨l, m, hd, hne⟩
    have hid : OMA.S_mo_390325.onJet l * OMA.S_mo_390325.onJet m =
        Polynomial.C (l.a * m.a) + Polynomial.C (l.a * m.b + l.b * m.a) * Polynomial.X
        + Polynomial.C (l.a * m.c + l.b * m.b + l.c * m.a) * Polynomial.X ^ 2
        + Polynomial.C (l.b * m.c + l.c * m.b) * Polynomial.X ^ 3
        + Polynomial.C (l.c * m.c) * Polynomial.X ^ 4 := by
      simp only [OMA.S_mo_390325.onJet, map_add, map_mul]
      ring
    rw [hid, Polynomial.X_pow_dvd_iff] at hd
    have c0 : l.a * m.a = 0 := by
      have h := hd 0 (by norm_num)
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C] at h
      simpa using h
    have c1 : l.a * m.b + l.b * m.a = 0 := by
      have h := hd 1 (by norm_num)
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C] at h
      simpa using h
    have c2 : l.a * m.c + l.b * m.b + l.c * m.a = 0 := by
      have h := hd 2 (by norm_num)
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C] at h
      simpa using h
    rcases mul_ne_zero_iff.1 hne with ⟨hl, hm⟩
    simp only [OMA.S_mo_390325.atP] at hl hm
    have key : l.a = 0 ∧ m.a = 0 := by
      rcases mul_eq_zero.1 c0 with ha | ha
      · refine ⟨ha, ?_⟩
        rw [ha] at c1 hl
        have hb : l.b ≠ 0 := by rwa [zero_add] at hl
        have h1 : l.b * m.a = 0 := by linear_combination c1
        exact (mul_eq_zero.1 h1).resolve_left hb
      · refine ⟨?_, ha⟩
        rw [ha] at c1 hm
        have hb : m.b ≠ 0 := by rwa [zero_add] at hm
        have h1 : l.a * m.b = 0 := by linear_combination c1
        exact (mul_eq_zero.1 h1).resolve_right hb
    obtain ⟨ha, hma⟩ := key
    rw [ha] at hl
    rw [hma] at hm
    rw [ha, hma] at c2
    have hb : l.b ≠ 0 := by rwa [zero_add] at hl
    have hmb : m.b ≠ 0 := by rwa [zero_add] at hm
    have h2 : l.b * m.b = 0 := by linear_combination c2
    exact mul_ne_zero hb hmb h2
