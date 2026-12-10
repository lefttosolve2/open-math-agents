import OMAStatements.S_mo_209414
import Mathlib

/-!
Part 1: for a clamped test function f, the integrand is the derivative of f' g, whose values at
0 and 1 vanish, so the identity holds for every boundary pair b.
Part 2: with u = x ^ n, the L² norm is 1 / sqrt (2n+1) while u 1 = 1, so no constant C works.
-/

theorem OMA.solution : type_of% @OMA.S_mo_209414.main := by
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ 1 g → ∀ b : ℝ × ℝ, OMA.S_mo_209414.GreenIdentity g b := by
    intro g hg b
    unfold OMA.S_mo_209414.GreenIdentity OMA.S_mo_209414.Test
    rintro f ⟨hf, -, -, h0, h1⟩
    have hdf : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
    have hf2 : ContDiff ℝ (1 + 1) f := by
      rw [one_add_one_eq_two]
      exact hf
    have hc2 : Continuous (deriv (deriv f)) := hf2.deriv'.continuous_deriv_one
    have hgc : Continuous (deriv g) := hg.continuous_deriv_one
    have hgd : Differentiable ℝ g := hg.differentiable (by simp)
    have hI : ∫ x in (0 : ℝ)..1, (deriv f x * deriv g x + deriv (deriv f) x * g x) =
        deriv f 1 * g 1 - deriv f 0 * g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => ((hdf x).hasDerivAt.mul (hgd x).hasDerivAt).congr_deriv (by ring))
        (((hdf.continuous.mul hgc).add (hc2.mul hg.continuous)).intervalIntegrable 0 1)
    rw [hI, h0, h1]
    simp
  refine ⟨fun g hg => ⟨key g hg, (0, 0), (1, 0), by simp, key g hg _, key g hg _⟩, ?_⟩
  rintro N hN ⟨C, hC, hb⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, C ^ 2 ≤ n := ⟨_, Nat.le_ceil _⟩
  have hu : ContDiff ℝ ⊤ (fun x : ℝ => x ^ n) := by fun_prop
  have hint : ∫ x in (0 : ℝ)..1, (x ^ n) ^ 2 = 1 / (2 * n + 1) := by
    simp_rw [← pow_mul]
    rw [integral_pow, one_pow, zero_pow (by omega), sub_zero, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have h1 : N (fun x : ℝ => x ^ n) ≤ Real.sqrt (∫ x in (0 : ℝ)..1, (x ^ n) ^ 2) := hN _ hu
  rw [hint] at h1
  have h2 : |(1 : ℝ) ^ n| ≤ C * N (fun x : ℝ => x ^ n) := hb _ hu
  rw [one_pow, abs_one] at h2
  have hs0 : 0 ≤ Real.sqrt (1 / (2 * (n : ℝ) + 1)) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (1 / (2 * (n : ℝ) + 1)) ^ 2 = 1 / (2 * n + 1) :=
    Real.sq_sqrt (by positivity)
  have h4 : 1 ≤ C * Real.sqrt (1 / (2 * (n : ℝ) + 1)) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 hC)
  have h5 : 1 ≤ C ^ 2 * Real.sqrt (1 / (2 * (n : ℝ) + 1)) ^ 2 := by nlinarith
  rw [hs2, mul_one_div, le_div_iff₀ (by positivity)] at h5
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith
