import OMAStatements.S_mo_390325
import Mathlib

namespace OMA.Pre390325
open OMA.S_mo_390325 Polynomial

theorem e0 (l m : Line) : (onJet l * onJet m).coeff 0 = l.a * m.a := by
  simp [onJet, Polynomial.mul_coeff_zero]

theorem e1 (l m : Line) : (onJet l * onJet m).coeff 1 = l.a * m.b + l.b * m.a := by
  simp [onJet, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, Polynomial.coeff_X,
    Polynomial.coeff_C, Polynomial.coeff_X_pow]

theorem e2 (l m : Line) :
    (onJet l * onJet m).coeff 2 = l.a * m.c + l.b * m.b + l.c * m.a := by
  simp [onJet, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, Polynomial.coeff_X,
    Polynomial.coeff_C, Polynomial.coeff_X_pow]
  ring

end OMA.Pre390325

open OMA.S_mo_390325 OMA.Pre390325 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_390325.main := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro l hl
    have h1 : jetLen l ≤ 2 := by
      unfold jetLen
      split_ifs with h1 h2 h3
      · omega
      · omega
      · omega
      · exfalso
        rcases hl with h | h | h
        · exact h1 h
        · exact h2 h
        · exact h3 h
    have h2 : (if atP l = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  · rintro ⟨l, m, hdvd, hne⟩
    rw [Polynomial.X_pow_dvd_iff] at hdvd
    have c0 := hdvd 0 (by norm_num)
    have c1 := hdvd 1 (by norm_num)
    have c2 := hdvd 2 (by norm_num)
    rw [e0] at c0
    rw [e1] at c1
    rw [e2] at c2
    unfold atP at hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
    rcases mul_eq_zero.mp c0 with h | h
    · rw [h, zero_add] at h1
      rw [h, zero_mul, zero_add] at c1
      have hma : m.a = 0 := (mul_eq_zero.mp c1).resolve_left h1
      rw [hma, zero_add] at h2
      rw [h, hma, zero_mul, mul_zero, zero_add, add_zero] at c2
      rcases mul_eq_zero.mp c2 with h3 | h3
      · exact h1 h3
      · exact h2 h3
    · rw [h, zero_add] at h2
      rw [h, mul_zero, add_zero] at c1
      have hla : l.a = 0 := (mul_eq_zero.mp c1).resolve_right h2
      rw [hla, zero_add] at h1
      rw [h, hla, zero_mul, mul_zero, zero_add, add_zero] at c2
      rcases mul_eq_zero.mp c2 with h3 | h3
      · exact h1 h3
      · exact h2 h3
