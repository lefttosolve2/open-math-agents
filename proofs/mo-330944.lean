import OMAStatements.S_mo_330944
import Mathlib

open OMA.S_mo_330944 Finset

theorem OMA.solution : type_of% @OMA.S_mo_330944.main := by
  refine ⟨10, by norm_num, fun n f i hi => ?_⟩
  set r := i % 2; set m := (n + 1 - r) / 2; set j := i / 2
  set g : ℕ → ℝ := fun s => f (2 * s + r)
  have hj : j < m := by omega
  have hg : g j = f i := congrArg f (by omega : 2 * j + r = i)
  have hsub (k M : ℕ) (h : ∀ s < k, 2 * s + r < M) (u : ℕ → ℝ) :
      ∑ s ∈ range k, u (2 * s + r) ^ 2 ≤ ∑ s ∈ range M, u s ^ 2 := by
    rw [← sum_image (f := fun s => u s ^ 2) (g := fun s => 2 * s + r) fun _ _ _ _ he => by dsimp only at he; omega]
    exact sum_le_sum_of_subset_of_nonneg (fun a ha => by
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ha; exact mem_range.mpr (h s (mem_range.mp hs)))
      fun _ _ _ => sq_nonneg _
  have h₀ : ∑ s ∈ range m, g s ^ 2 ≤ ∑ s ∈ range n, f s ^ 2 :=
    hsub m n (fun s hs => by omega) f
  have h₁ : ∑ s ∈ range (m - 1), (g (s + 1) - g s) ^ 2 ≤ ∑ s ∈ range (n - 2), (f (s + 2) - f s) ^ 2 := by
    simpa [g, show ∀ s, 2 * (s + 1) + r = 2 * s + r + 2 by omega] using
      hsub (m - 1) (n - 2) (fun s hs => by omega) fun s => f (s + 2) - f s
  set D := ∑ s ∈ range (m - 1), (g (s + 1) - g s) ^ 2
  have hp (k : ℕ) (hk : k < m) : (g k - g 0) ^ 2 ≤ m * D := by
    rw [← sum_range_sub g k]
    have hcs := sum_mul_sq_le_sq_mul_sq (range k) (fun _ => (1 : ℝ)) fun s => g (s + 1) - g s
    simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hcs
    have hs : ∑ s ∈ range k, (g (s + 1) - g s) ^ 2 ≤ D :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => sq_nonneg _
    exact hcs.trans (mul_le_mul (by exact_mod_cast hk.le) hs (by positivity) (by positivity))
  have hsum := sum_le_sum fun k (hk : k ∈ range m) =>
    (by nlinarith only [hp j hj, hp k (mem_range.mp hk), sq_nonneg (g j - 2 * g k),
      sq_nonneg (g j + g k - 2 * g 0)] : g j ^ 2 ≤ 2 * g k ^ 2 + 8 * m * D)
  simp only [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum, hg] at hsum
  set S := ∑ s ∈ range n, f s ^ 2; set T := ∑ s ∈ range (n - 2), (f (s + 2) - f s) ^ 2
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hnm : (n : ℝ) ≤ 3 * m := by exact_mod_cast (show n ≤ 3 * m by omega)
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hds := mul_le_mul (pow_le_pow_left₀ (by positivity) hmn 2) h₁ (by positivity) (by positivity)
  have hsc : (n : ℝ) * f i ^ 2 ≤ 100 * (S + (n : ℝ) ^ 2 / 4 * T) := by
    have hstep := mul_le_mul_of_nonneg_right hnm (sq_nonneg (f i))
    have hS : 0 ≤ S := by positivity
    have hT : 0 ≤ (n : ℝ) ^ 2 * T := by positivity
    nlinarith only [hsum, hstep, h₀, hds, hS, hT]
  have hnn : 0 ≤ discreteNormSq n f := by unfold discreteNormSq; positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt hnn]; norm_num
  unfold discreteNormSq
  exact ((le_div_iff₀ hn).mpr (by simpa [mul_comm] using hsc)).trans_eq (by ring)
