import OMAStatements.S_mo_203178
import Mathlib

namespace OMA.Aux203178

open MeasureTheory

/-- Trace estimate: apply the fundamental theorem of calculus to `a * (2 t - 1) * u t ^ 2`. -/
lemma trace_bound (a : ℝ) (ha : 1 ≤ a) (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) :
    a * (u 0 ^ 2 + u 1 ^ 2) ≤ 3 * ∫ t in (0:ℝ)..1, (deriv u t) ^ 2 + (a * u t) ^ 2 := by
  have hd : Continuous (deriv u) := hu.continuous_deriv_one
  have hc : Continuous u := hu.continuous
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => a * ((2 * s - 1) * u s ^ 2))
      (a * (2 * u t ^ 2 + (2 * t - 1) * (2 * u t * deriv u t))) t := by
    intro t
    have h1 : HasDerivAt u (deriv u t) t := (hu.differentiable one_ne_zero t).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h3 : HasDerivAt (fun s => u s ^ 2) (2 * u t * deriv u t) t := by
      simpa using h1.fun_pow 2
    exact (h2.mul h3).const_mul a
  have hint : ∫ t in (0:ℝ)..1, a * (2 * u t ^ 2 + (2 * t - 1) * (2 * u t * deriv u t))
      = a * (u 0 ^ 2 + u 1 ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [← hint, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  obtain ⟨ht0, ht1⟩ := ht
  have e1 : 0 ≤ (deriv u t - a * (2 * t - 1) * u t) ^ 2 := sq_nonneg _
  have e2 : 0 ≤ a ^ 2 * u t ^ 2 * (1 - (2 * t - 1) ^ 2) := by
    apply mul_nonneg (by positivity)
    nlinarith
  have e3 : 0 ≤ a * (a - 1) * u t ^ 2 := by
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  nlinarith [sq_nonneg (deriv u t)]

/-- Extension: `u t = x (1 - t)^(M+1) + y t^(M+1)` with `M = ⌊a⌋₊`. -/
lemma ext_bound (a : ℝ) (ha : 1 ≤ a) (x y : ℝ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 1 u ∧ u 0 = x ∧ u 1 = y ∧
      (∫ t in (0:ℝ)..1, (deriv u t) ^ 2 + (a * u t) ^ 2) ≤ 5 * (a * (x ^ 2 + y ^ 2)) := by
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, (M : ℝ) ≤ a ∧ a < M + 1 :=
    ⟨⌊a⌋₊, Nat.floor_le (by linarith), Nat.lt_floor_add_one a⟩
  refine ⟨fun t => x * (1 - t) ^ (M + 1) + y * t ^ (M + 1), by fun_prop, by simp, by simp, ?_⟩
  have hderiv : ∀ t : ℝ, deriv (fun t : ℝ => x * (1 - t) ^ (M + 1) + y * t ^ (M + 1)) t
      = -((M + 1) * x * (1 - t) ^ M) + (M + 1) * y * t ^ M := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ (M + 1))
        (((M + 1 : ℕ) : ℝ) * (1 - t) ^ M * (-1)) t := by
      have := ((hasDerivAt_id t).const_sub 1).fun_pow (M + 1)
      simpa using this
    have h2 : HasDerivAt (fun s : ℝ => s ^ (M + 1)) (((M + 1 : ℕ) : ℝ) * t ^ M) t := by
      simpa using hasDerivAt_pow (M + 1) t
    have h3 := (h1.const_mul x).fun_add (h2.const_mul y)
    rw [h3.deriv]
    push_cast
    ring
  simp only [hderiv]
  have hI1 : ∀ k : ℕ, ∫ t in (0:ℝ)..1, t ^ k = 1 / ((k : ℝ) + 1) := by
    intro k
    rw [integral_pow]
    simp
  have hI2 : ∀ k : ℕ, ∫ t in (0:ℝ)..1, (1 - t) ^ k = 1 / ((k : ℝ) + 1) := by
    intro k
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ k) 1]
    simp
  have hG : ∫ t in (0:ℝ)..1,
      (2 * ((M : ℝ) + 1) ^ 2 * x ^ 2 * (1 - t) ^ (M * 2)
        + 2 * ((M : ℝ) + 1) ^ 2 * y ^ 2 * t ^ (M * 2))
      + (2 * a ^ 2 * x ^ 2 * (1 - t) ^ ((M + 1) * 2) + 2 * a ^ 2 * y ^ 2 * t ^ ((M + 1) * 2))
      = (2 * ((M : ℝ) + 1) ^ 2 * x ^ 2 * (1 / (((M * 2 : ℕ) : ℝ) + 1))
        + 2 * ((M : ℝ) + 1) ^ 2 * y ^ 2 * (1 / (((M * 2 : ℕ) : ℝ) + 1)))
      + (2 * a ^ 2 * x ^ 2 * (1 / ((((M + 1) * 2 : ℕ) : ℝ) + 1))
        + 2 * a ^ 2 * y ^ 2 * (1 / ((((M + 1) * 2 : ℕ) : ℝ) + 1))) := by
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hI1, hI1, hI2, hI2]
  have hmono : (∫ t in (0:ℝ)..1,
      (-((M + 1) * x * (1 - t) ^ M) + (M + 1) * y * t ^ M) ^ 2
        + (a * (x * (1 - t) ^ (M + 1) + y * t ^ (M + 1))) ^ 2)
      ≤ ∫ t in (0:ℝ)..1,
      (2 * ((M : ℝ) + 1) ^ 2 * x ^ 2 * (1 - t) ^ (M * 2)
        + 2 * ((M : ℝ) + 1) ^ 2 * y ^ 2 * t ^ (M * 2))
      + (2 * a ^ 2 * x ^ 2 * (1 - t) ^ ((M + 1) * 2)
        + 2 * a ^ 2 * y ^ 2 * t ^ ((M + 1) * 2)) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t _
    rw [pow_mul, pow_mul, pow_mul, pow_mul]
    nlinarith [sq_nonneg ((M + 1) * x * (1 - t) ^ M + (M + 1) * y * t ^ M),
      sq_nonneg (a * (x * (1 - t) ^ (M + 1)) - a * (y * t ^ (M + 1)))]
  refine hmono.trans ?_
  rw [hG]
  have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have c1 : 2 * ((M : ℝ) + 1) ^ 2 * (1 / (((M * 2 : ℕ) : ℝ) + 1)) ≤ 4 * a := by
    push_cast
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have c2 : 2 * a ^ 2 * (1 / ((((M + 1) * 2 : ℕ) : ℝ) + 1)) ≤ a := by
    push_cast
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hx : 0 ≤ x ^ 2 := sq_nonneg x
  have hy : 0 ≤ y ^ 2 := sq_nonneg y
  have k1 := mul_le_mul_of_nonneg_right c1 hx
  have k2 := mul_le_mul_of_nonneg_right c1 hy
  have k3 := mul_le_mul_of_nonneg_right c2 hx
  have k4 := mul_le_mul_of_nonneg_right c2 hy
  nlinarith

end OMA.Aux203178

theorem OMA.solution : type_of% @OMA.S_mo_203178.main := by
  refine ⟨5, by norm_num, fun n a ha => ⟨fun u hu => ?_, fun x y => ?_⟩⟩
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h := OMA.Aux203178.trace_bound (a j) (ha j) (u j) (hu j)
    have hnn : 0 ≤ ∫ t in (0:ℝ)..1, (deriv (u j) t) ^ 2 + (a j * u j t) ^ 2 := by
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro t _
      positivity
    unfold OMA.S_mo_203178.ends OMA.S_mo_203178.bulk
    linarith
  · choose u hu using fun j => OMA.Aux203178.ext_bound (a j) (ha j) (x j) (y j)
    refine ⟨u, fun j => ⟨(hu j).1, (hu j).2.1, (hu j).2.2.1⟩, ?_⟩
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact (hu j).2.2.2
