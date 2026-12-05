import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1

/-!
Bridge step: if for every `k ≥ 1` the real cosine and sine sums of `2πh(3/2)^m` are eventually
bounded by `N / k`, then the complex Weyl averages `(1/N) ∑ exp(2πih(3/2)^m)` tend to `0`.
Proof: write each exponential as `cos + i sin`, bound the norm of the complex sum by the two
real sums, and pick `k` with `2 / k < ε`.
-/

namespace OMAStepThreeHalvesBridge

open Filter
open scoped Topology

lemma exp_eq (h : ℕ) (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ)) =
      ((Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ) * Complex.I := by
  have : (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ)) =
      ((2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma norm_sum_le (h N : ℕ) :
    ‖∑ m ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))‖ ≤
      |∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| +
      |∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| := by
  simp_rw [exp_eq]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

end OMAStepThreeHalvesBridge

open Filter OMAStepThreeHalvesBridge in
theorem OMA.solution : OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1.H1 := by
  intro hyp h hpos h2 h3
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < k := lt_trans (by positivity) hk
    exact_mod_cast this
  obtain ⟨N₀, hN₀⟩ := hyp h k hpos h2 h3 hk1
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨hc, hs⟩ := hN₀ N hNN₀
  rw [dist_zero_right, norm_div, Complex.norm_natCast, div_lt_iff₀ hNpos]
  refine (norm_sum_le h N).trans_lt ?_
  have hsum : (k : ℝ) * (|∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| +
      |∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)|) ≤ 2 * N := by
    linarith
  have h2k : 2 < ε * k := by
    rw [div_lt_iff₀ hε] at hk; linarith
  have : (k : ℝ) * (|∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| +
      |∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)|) < k * (ε * N) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hkpos.le
