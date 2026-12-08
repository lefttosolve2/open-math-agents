import Research.PowerDigitDensity
import Research.UniformBlockDensity

namespace PowerSuffix
open Finset

/-- Bound a binomial tail by weighting each digit string by two for each non-five. -/
theorem weighted_tail (k m : ℕ) (h : m ≤ k+1) :
    2^(k-m) * (∑ i ∈ range m, k.choose i * 9^(k-i)) ≤ 19^k := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ range m, (18^(k-i) * k.choose i) := by
      apply sum_le_sum
      intro i hi
      have p : 2^(k-m) ≤ 2^(k-i) := Nat.pow_le_pow_right (by decide) (by
        have := mem_range.mp hi
        omega)
      calc
        _ = (2^(k-m) * 9^(k-i)) * k.choose i := by ring
        _ ≤ (2^(k-i) * 9^(k-i)) * k.choose i := by gcongr
        _ = _ := by rw [← mul_pow]; norm_num
    _ ≤ ∑ i ∈ range (k+1), (18^(k-i) * k.choose i) := sum_le_sum_of_subset (range_mono h)
    _ = _ := by simpa using (add_pow (1 : ℕ) 18 k).symm

private theorem weighted_concentration (t : ℕ) :
    4^t * (∑ i ∈ range t, (20*t).choose i * 9^(20*t-i)) ≤ 3^t * 10^(20*t) := by
  have a := weighted_tail (20*t) t (by omega)
  rw [show 20*t-t=19*t by omega] at a
  have b := Nat.pow_le_pow_left (by decide : 4*19^20 ≤ 3*10^20*2^19) t
  simp only [mul_pow,← pow_mul] at b
  apply Nat.le_of_mul_le_mul_right (c := 2^(19*t)) _ (by positivity)
  calc
    _ = 4^t * (2^(19*t) * (∑ i ∈ range t, (20*t).choose i * 9^(20*t-i))) := by ring
    _ ≤ 4^t * 19^(20*t) := Nat.mul_le_mul_left _ a
    _ ≤ _ := b

/-- In every translated block of 10^(20t+4) exponents, at most a (3/4)^t
fraction of the powers have fewer than t fives in their whole decimal expansion. -/
theorem growing_digit_count (t start : ℕ) :
    4^t * ((range (10^(20*t+4))).filter fun i =>
      (Nat.digits 10 (3^(start+i))).count 5 < t).card ≤ 3^t * 10^(20*t+4) := by
  calc
    _ ≤ 4^t * (10000 * (∑ i ∈ range t, (20*t).choose i * 9^(20*t-i))) :=
      Nat.mul_le_mul_left _ (few_digits_uniform_bound (20*t) start t)
    _ = 10000 * (4^t * (∑ i ∈ range t, (20*t).choose i * 9^(20*t-i))) := by ring
    _ ≤ 10000 * (3^t * 10^(20*t)) := Nat.mul_le_mul_left _ (weighted_concentration t)
    _ = _ := by rw [pow_add]; ring

/-- On any interval of length N ≥ 10000, the threshold can be chosen from the
decimal length of N, uniformly in the initial exponent. -/
theorem logarithmic_digit_count (N start : ℕ) (hN : 10000 ≤ N) :
    let t := (Nat.log 10 N - 4) / 20
    (((range N).filter fun i => (Nat.digits 10 (3^(start+i))).count 5 < t).card : ℝ) ≤
      2 * ((3:ℝ)/4)^t * N := by
  let t := (Nat.log 10 N - 4) / 20
  let L := 10^(20*t+4)
  let C := 3^t * L / 4^t
  let F : Set ℕ := {n | (Nat.digits 10 (3^n)).count 5 < t}
  have hL : 0 < L := by dsimp [L]; positivity
  have blocks (b : ℕ) : UniformBlockDensity.count F b L ≤ C := by
    classical
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4^t)).mpr
    simpa only [UniformBlockDensity.count, F, Set.mem_ofPred_eq, Nat.mul_comm _ (4^t), L]
      using growing_digit_count t b
  have hscale : L ≤ N := by
    have hmin : 4 ≤ Nat.log 10 N := by
      simpa only [show Nat.log 10 10000 = 4 by decide] using (Nat.log_mono_right (b := 10) hN)
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 10) (show 20*t+4 ≤ Nat.log 10 N by
      dsimp [t]; omega))
    exact Nat.pow_log_le_self _ (by omega)
  have hr : (C : ℝ) / L ≤ ((3:ℝ)/4)^t := by
    have hc : C * 4^t ≤ 3^t * L := Nat.div_mul_le_self _ _
    rw [div_pow]
    apply (div_le_div_iff₀ (by exact_mod_cast hL) (by positivity)).mpr
    exact_mod_cast hc
  have main : (UniformBlockDensity.count F start N : ℝ) ≤ 2 * ((3:ℝ)/4)^t * N := calc
    _ ≤ 2 * ((C : ℝ)/L) * N := UniformBlockDensity.from_one_block hL blocks start N hscale
    _ ≤ 2 * ((3:ℝ)/4)^t * N := by gcongr
  simpa only [UniformBlockDensity.count, F, Set.mem_ofPred_eq, t] using main

#print axioms growing_digit_count
#print axioms logarithmic_digit_count
end PowerSuffix
