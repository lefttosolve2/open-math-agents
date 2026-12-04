import OMAStatements.S_mo_327176
import Mathlib

open OMA.S_mo_327176

theorem OMA.solution : type_of% @OMA.S_mo_327176.main := by
  intro k _ _ _
  rintro ⟨β, hfin, hzero, hinf⟩
  have h₀ : (Polynomial.idealX k).valuation (RatFunc k) β < 1 := by
    simpa using hzero
  have hall (v : IsDedekindDomain.HeightOneSpectrum (Polynomial k)) :
      v.valuation (RatFunc k) β ≤ 1 := by
    by_cases hv : v = Polynomial.idealX k
    · simpa [hv] using h₀.le
    · exact hfin v hv
  obtain ⟨p, hp⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (RatFunc k) β hall
  have he : 1-β = algebraMap (Polynomial k) (RatFunc k) (1-p) := by
    simp [hp]
  have hp₁ : 1 - p = 0 := by
    by_contra hn
    rw [he, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial k hn] at hinf
    have hb := WithZero.exp_le_exp.mpr (show (0 : ℤ) ≤ ((1-p).natDegree : ℤ) by positivity)
    have hb' : 1 ≤ WithZero.exp (((1-p).natDegree : ℤ)) := by simpa using hb
    exact (not_lt_of_ge hb') hinf
  have hb : β = 1 := sub_eq_zero.mp (he.trans (by simp [hp₁])) |>.symm
  simp [hb] at h₀
