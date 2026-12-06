import OMAStatements.S_mo_314180
import Mathlib

/-!
# Proof of mo-314180

Proves that rational lattice covolumes do not extend continuously to `ℝ` by taking
`a = n`, `b = 1` so `b / a → 0` while `√(n^2 + 1) → ∞`, contradicting continuity
at `0` where `f(0/1) = 1`.
-/

open OMA.S_mo_314180

theorem OMA.solution : type_of% @OMA.S_mo_314180.main := by
  rintro ⟨f, hcont, hcov⟩
  have h0 : f 0 = 1 := by
    have h := hcov 1 0 (by norm_num) isCoprime_one_left
    simpa using h
  have hnhds : ∀ᶠ x in nhds (0 : ℝ), |f x - 1| < 1 := by
    have hlt : f 0 ∈ Set.Ioo (0 : ℝ) 2 := by rw [h0]; norm_num
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hlt)] with x hx
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ, hball⟩ := hnhds
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / δ) 3)
  have hnδ : 1 / δ < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hn3 : (3 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ne : (n : ℤ) ≠ 0 := by
    intro h
    have : (n : ℝ) = 0 := by exact_mod_cast h
    linarith
  have hdist : dist ((1 : ℝ) / (n : ℝ)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hn_pos), one_div_lt hn_pos hδ]
    exact hnδ
  have hclose := hball hdist
  have hval : f ((1 : ℝ) / (n : ℝ)) = Real.sqrt (((n : ℤ) : ℝ) ^ 2 + ((1 : ℤ) : ℝ) ^ 2) := by
    simpa using hcov (n : ℤ) 1 hn_ne isCoprime_one_right
  have hge : (3 : ℝ) ≤ f ((1 : ℝ) / (n : ℝ)) := by
    rw [hval]
    have h9 : (3 : ℝ) ^ 2 ≤ ((n : ℤ) : ℝ) ^ 2 + ((1 : ℤ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    exact Real.le_sqrt_of_sq_le h9
  rw [abs_lt] at hclose
  linarith
