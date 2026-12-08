import Research.SuffixFiveMoments

namespace PowerSuffix
open Finset DecimalDigitCounts

/-- The mean of the complete padded suffix is k/10 + 93/500. -/
theorem suffix_mean (k start : ℕ) :
    (∑ i ∈ range (10^(k+4)), (fives (k+4) (3^(start+i)) : ℝ)) / 10^(k+4) =
      (k : ℝ)/10 + 93/500 := by
  let D (i : ℕ) : ℝ := 10*(fives (k+4) (3^(start+i)) : ℝ) - k
  have h (i : ℕ) : 40*(fives (k+4) (3^(start+i)) : ℝ) - 4*k =
      (D i + 1)^2 - (D i + (-1))^2 := by dsimp [D]; ring
  have hs : (∑ i ∈ range (10^(k+4)), (40*(fives (k+4) (3^(start+i)) : ℝ) - 4*k)) =
      (∑ i ∈ range (10^(k+4)), (D i + 1)^2) - ∑ i ∈ range (10^(k+4)), (D i + (-1))^2 := by
    simp_rw [h]
    rw [sum_sub_distrib]
  simp only [D, suffix_second_moment, sum_sub_distrib, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
  apply (div_eq_iff (by positivity)).mpr
  simp only [pow_add] at hs ⊢
  linear_combination hs / 40

/-- The exact variance of the number of fives in the complete suffix is
9k/100 + 41851/250000, including the four low digits. -/
theorem suffix_variance (k start : ℕ) :
    (∑ i ∈ range (10^(k+4)), ((fives (k+4) (3^(start+i)) : ℝ) - ((k : ℝ)/10+93/500))^2) /
        10^(k+4) = 9*(k : ℝ)/100 + 41851/250000 := by
  have scale (x : ℝ) : (x-((k : ℝ)/10+93/500))^2 =
      (1/100)*(10*x-k+(-93/50))^2 := by ring
  simp_rw [scale, ← mul_sum, suffix_second_moment]
  apply (div_eq_iff (by positivity)).mpr
  rw [pow_add]
  ring

end PowerSuffix

#print axioms PowerSuffix.suffix_mean
#print axioms PowerSuffix.suffix_variance
