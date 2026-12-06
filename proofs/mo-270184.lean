import OMAStatements.S_mo_270184
import Mathlib

open OMA.S_mo_270184 in
theorem OMA.solution : type_of% @OMA.S_mo_270184.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have h01 := hp.2 0 1 (by decide)
    have h21 := hp.2 2 1 (by decide)
    have h02 := hp.2 0 2 (by decide)
    set u := p 0
    set v := p 1
    set q := p 2
    refine ⟨wedge u q * v.2, -(wedge u q * v.1), -(wedge q v * u.2), wedge q v * u.1, ?_, ?_⟩
    · have : wedge u q * v.2 * (wedge q v * u.1) - -(wedge u q * v.1) * -(wedge q v * u.2)
          = wedge u q * wedge q v * wedge u v := by simp only [wedge]; ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero h02 h21) h01
    · intro i
      fin_cases i <;> simp [standard, wedge, u, v, q] <;> ring
  · refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [standard]
    · fin_cases i <;> fin_cases j <;> simp_all [standard, wedge]
  · refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [standard]
    · fin_cases i <;> fin_cases j <;> simp_all [standard, wedge]
  · refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [reversed]
    · fin_cases i <;> fin_cases j <;> simp_all [reversed, wedge]
  · rintro ⟨a, b, c, d, hdet, h⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp [standard, reversed, wedge] at h0 h1 h2
    subst h0 h1
    have hd : d = -a := by linarith
    subst hd
    nlinarith [sq_nonneg a]
