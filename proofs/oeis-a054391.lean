import OMAStatements.S_oeis_a054391
import Mathlib

open PowerSeries OMA.S_oeis_a054391

theorem OMA.solution : type_of% @OMA.S_oeis_a054391.main := by
  intro S A M B hs0 hs ha hm hb
  have he : S ^ 2 = (1-X-2*X^2*M)^2 := by
    linear_combination hs + 4*X^2*hm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · rw [D,h] at ha
    have hdiv : (2*X : PowerSeries ℚ) * (A*(1-X-X*M) - (1-X*M)) = 0 := by
      linear_combination -ha
    have htwo : (2 : PowerSeries ℚ) ≠ 0 := by
      intro hh
      have heq : (1 : PowerSeries ℚ) + 1 = 0 := by simpa only [one_add_one_eq_two] using hh
      have hc := congrArg (PowerSeries.constantCoeff (R:=ℚ)) heq
      rw [map_add, map_one, map_zero] at hc
      norm_num at hc
    have hne : (2*X : PowerSeries ℚ) ≠ 0 := mul_ne_zero htwo PowerSeries.X_ne_zero
    have hA := sub_eq_zero.mp ((mul_eq_zero.mp hdiv).resolve_left hne)
    clear hs0 hs he h ha hdiv hne
    constructor <;> grobner
  · have hh := congrArg (PowerSeries.constantCoeff (R:=ℚ)) h
    norm_num [hs0] at hh
