import Research.PowerDigitDensity
import Research.UniformBlockDensity

namespace FewDigitAsymptotics
open Filter Topology Finset

/-- The fraction of padded k-digit strings with fewer than m fives vanishes. -/
theorem binomial_tail (m : ℕ) :
    Tendsto (fun k : ℕ => ((∑ i ∈ range m, k.choose i * 9^(k-i) : ℕ) : ℝ) / 10^k)
      atTop (𝓝 0) := by
  have term (i : ℕ) :
      Tendsto (fun k : ℕ => ((k.choose i : ℝ) * 9^(k-i)) / 10^k) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => by positivity) _ (tendsto_pow_const_mul_const_pow_of_lt_one i
      (r := (9:ℝ)/10) (by norm_num) (by norm_num))
    intro k
    rw [div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul (by exact_mod_cast Nat.choose_le_pow k i) _ (by positivity) (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_div,
    Finset.sum_const_zero] using (tendsto_finsetSum (range m) (fun i _ => term i))

/-- Uniformly in the starting exponent, powers with fewer than m decimal fives
occupy an arbitrarily small fraction of every sufficiently long interval. -/
theorem full_digit_zero_density (m : ℕ) :
    UniformBlockDensity.ZeroDensity {n | (Nat.digits 10 (3^n)).count 5 < m} := by
  apply UniformBlockDensity.of_tendsto (fun k => 10^(k+4))
    (fun k => 10000 * (∑ i ∈ range m, k.choose i * 9^(k-i))) (fun _ => by positivity)
  · intro k start
    classical
    simpa only [UniformBlockDensity.count,Set.mem_ofPred_eq] using
      PowerSuffix.few_digits_uniform_bound k start m
  · have e (k : ℕ) (x : ℕ) :
        ((10000*x : ℕ) : ℝ) / ((10^(k+4) : ℕ) : ℝ) = (x : ℝ)/10^k := by
      push_cast
      rw [pow_add]
      ring
    simpa only [e] using binomial_tail m

#print axioms binomial_tail
#print axioms full_digit_zero_density
end FewDigitAsymptotics
