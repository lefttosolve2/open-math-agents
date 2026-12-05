import OMAStatements.S_arxiv_2411_07564
import Mathlib

/-!
Termwise proof of the Bessel recursions: with `t_ν(k) = c^k y^(2k) / (k! Γ(ν+k+1))` and
`1/Γ(s) = s/Γ(s+1)` (valid for every real `s` with Mathlib's junk values) one gets
`t_{ν-1}(k+1) - ν t_ν(k+1) = c y² t_{ν+1}(k)` and `t_{ν-1}(0) - ν t_ν(0) = 0`; summability
comes from `Γ ≥ 1` on `[2, ∞)`. The two three-term recurrences for `W` are then algebra.
-/

open OMA.S_arxiv_2411_07564 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_07564.main := by
  have hrec : ∀ s : ℝ, 1 / Real.Gamma s = s / Real.Gamma (s + 1) := by
    intro s
    by_cases hs : s = 0
    · rw [hs, Real.Gamma_zero, zero_div, div_zero]
    · rw [Real.Gamma_add_one hs, div_mul_eq_div_div, div_self hs]
  have key : ∀ (c y ν : ℝ) (t : ℝ → ℕ → ℝ), |c| = 1 → 0 < y →
      (∀ μ k, t μ k = c ^ k / ((k.factorial : ℝ) * Real.Gamma (μ + k + 1)) * y ^ (2 * k)) →
      c * (y ^ (ν + 1) * ∑' k, t (ν + 1) k) =
        -(ν / y) * (y ^ ν * ∑' k, t ν k) + y ^ (ν - 1) * ∑' k, t (ν - 1) k := by
    intro c y ν t hc hy ht
    have hs : ∀ μ, Summable (t μ) := by
      intro μ
      obtain ⟨N, hN⟩ := exists_nat_ge (1 - μ)
      apply Summable.of_norm_bounded_eventually_nat (Real.summable_pow_div_factorial (y ^ 2))
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
      have hΓ : 1 ≤ Real.Gamma (μ + k + 1) := by
        have h2 : (2 : ℝ) ≤ μ + k + 1 := by linarith
        have := Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h2) h2
        rwa [Real.Gamma_two] at this
      have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      rw [ht, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hc, one_pow,
        abs_of_pos (mul_pos hf (by linarith)), abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ (2 * k)),
        ← pow_mul, div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left (by positivity) hf (le_mul_of_one_le_right hf.le hΓ)
    have pt : ∀ n : ℕ, t (ν - 1) (n + 1) - ν * t ν (n + 1) = c * y ^ 2 * t (ν + 1) n := by
      intro n
      rw [ht, ht, ht]
      have e1 : (ν - 1 + ((n + 1 : ℕ) : ℝ) + 1) = ν + n + 1 := by push_cast; ring
      have e2 : (ν + ((n + 1 : ℕ) : ℝ) + 1) = (ν + n + 1) + 1 := by push_cast; ring
      have e3 : (ν + 1 + (n : ℝ) + 1) = (ν + n + 1) + 1 := by ring
      rw [e1, e2, e3]
      have e4 : c ^ (n + 1) / (((n + 1).factorial : ℝ) * Real.Gamma (ν + n + 1)) =
          c ^ (n + 1) / ((n + 1).factorial : ℝ) * (1 / Real.Gamma (ν + n + 1)) := by
        rw [mul_one_div, div_div]
      rw [e4, hrec, Nat.factorial_succ, Nat.cast_mul]
      obtain ⟨a, ha'⟩ : ∃ a : ℝ, a = (n : ℝ) + 1 := ⟨_, rfl⟩
      have ha : a ≠ 0 := by rw [ha']; positivity
      rw [Nat.cast_succ, ← ha']
      linear_combination (c ^ (n + 1) * y ^ (2 * (n + 1)) * ((n.factorial : ℝ))⁻¹ *
        (Real.Gamma (ν + n + 1 + 1))⁻¹) * (mul_inv_cancel₀ ha) -
        (c ^ (n + 1) * y ^ (2 * (n + 1)) * ((n.factorial : ℝ))⁻¹ *
        (Real.Gamma (ν + n + 1 + 1))⁻¹ * a⁻¹) * ha'
    have e0 : ∀ μ, t μ 0 = 1 / Real.Gamma (μ + 1) := by intro μ; rw [ht]; simp
    have h0 : t (ν - 1) 0 - ν * t ν 0 = 0 := by
      rw [e0, e0, sub_add_cancel, hrec ν, mul_one_div, sub_self]
    have h1 : ∑' k, t (ν - 1) k - ν * ∑' k, t ν k = ∑' k, (t (ν - 1) k - ν * t ν k) := by
      rw [Summable.tsum_sub (hs _) ((hs ν).mul_left ν), tsum_mul_left]
    have hsum : ∑' k, t (ν - 1) k - ν * ∑' k, t ν k = c * y ^ 2 * ∑' k, t (ν + 1) k := by
      rw [h1, tsum_eq_zero_add' (((hs (ν + 1)).mul_left (c * y ^ 2)).congr (fun n => (pt n).symm)),
        h0, zero_add, tsum_congr pt, tsum_mul_left]
    have e1 : y ^ ν = y ^ (ν - 1) * y := by rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
    rw [Real.rpow_add_one hy.ne' ν, e1]
    linear_combination (-(y ^ (ν - 1))) * hsum +
      (ν * y ^ (ν - 1) * ∑' k, t ν k) * (mul_inv_cancel₀ hy.ne')
  intro m x hx
  have hy : 0 < x / 2 := half_pos hx
  have RJ : ∀ ν, besselJ (ν + 1) x = 2 * ν / x * besselJ ν x - besselJ (ν - 1) x := by
    intro ν
    have h := key (-1) (x / 2) ν
      (fun μ k => (-1) ^ k / ((k.factorial : ℝ) * Real.Gamma (μ + k + 1)) * (x / 2) ^ (2 * k))
      (by norm_num) hy (fun _ _ => rfl)
    unfold besselJ
    linear_combination (-1) * h
  have RI : ∀ ν, besselI (ν + 1) x = -(2 * ν / x) * besselI ν x + besselI (ν - 1) x := by
    intro ν
    have h := key 1 (x / 2) ν
      (fun μ k => 1 / ((k.factorial : ℝ) * Real.Gamma (μ + k + 1)) * (x / 2) ^ (2 * k))
      (by norm_num) hy (fun _ _ => by rw [one_pow])
    unfold besselI
    linear_combination h
  have hJ0 := RJ (m - 1)
  have hI0 := RI (m - 1)
  rw [sub_add_cancel] at hJ0 hI0
  have hJ0' : besselJ (m - 1 - 1) x = 2 * (m - 1) / x * besselJ (m - 1) x - besselJ m x := by
    rw [hJ0]; ring
  have hI0' : besselI (m - 1 - 1) x = 2 * (m - 1) / x * besselI (m - 1) x + besselI m x := by
    rw [hI0]; ring
  refine ⟨RJ m, RI m, ?_, ?_⟩
  · intro hne
    unfold W F
    rw [add_sub_cancel_right, RJ m, RI m, hJ0', hI0']
    linear_combination (-(4 * m / x * besselI m x * besselJ m x)) * (mul_inv_cancel₀ hne)
  · intro hne
    have hI1' : besselI (m - 1) x = besselI (m + 1) x + 2 * m / x * besselI m x := by
      rw [RI m]; ring
    unfold W G
    rw [add_sub_cancel_right, RJ m, hJ0', hI0', hI1']
    linear_combination (-(4 * m / x * besselI m x * besselJ m x)) * (mul_inv_cancel₀ hne)
