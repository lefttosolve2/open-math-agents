import OMAStatements.S_arxiv_2306_01537
import Mathlib

/-!
Chernoff bound: for `k > α n` the weight `t ^ (k - α n)` with `t = α q / ((1 - α) p) ≥ 1` is at least
one, so the tail is at most `t ^ (-α n)` times the full binomial sum `(q + p t) ^ n`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_01537.main := by
  intro n p α hp hp1 hpα hα1
  have hq0 : 0 < 1 - p := by linarith
  have hα0 : 0 < 1 - α := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = α * (1 - p) / ((1 - α) * p) := ⟨_, rfl⟩
  have hs : (1 - α) * p / (α * (1 - p)) = t⁻¹ := by rw [ht, inv_div]
  have hpos : 0 < (1 - α) * p := mul_pos hα0 hp
  have ht1 : 1 ≤ t := by
    rw [ht, le_div_iff₀ hpos]
    nlinarith
  have htpos : 0 < t := by linarith
  rw [hs, ← ht]
  have hnn : ∀ k : ℕ, 0 ≤ (n.choose k : ℝ) * (p * t) ^ k * (1 - p) ^ (n - k) := fun k =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_pos hp htpos).le _))
      (pow_nonneg hq0.le _)
  have hr : 0 ≤ t⁻¹ ^ (α * (n : ℝ)) := Real.rpow_nonneg (inv_nonneg.2 htpos.le) _
  have key : ∀ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => α * (n : ℝ) < (k : ℝ)),
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤
        t⁻¹ ^ (α * (n : ℝ)) * ((n.choose k : ℝ) * (p * t) ^ k * (1 - p) ^ (n - k)) := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    have h1 : 1 ≤ t⁻¹ ^ (α * (n : ℝ)) * t ^ k := by
      rw [Real.inv_rpow htpos.le, ← Real.rpow_neg htpos.le, ← Real.rpow_natCast,
        ← Real.rpow_add htpos]
      exact Real.one_le_rpow ht1 (by linarith)
    have h0 : 0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.le _)) (pow_nonneg hq0.le _)
    calc (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
        = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * 1 := by ring
      _ ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (t⁻¹ ^ (α * (n : ℝ)) * t ^ k) :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = t⁻¹ ^ (α * (n : ℝ)) * ((n.choose k : ℝ) * (p * t) ^ k * (1 - p) ^ (n - k)) := by
          rw [mul_pow]; ring
  calc _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => α * (n : ℝ) < (k : ℝ)),
        t⁻¹ ^ (α * (n : ℝ)) * ((n.choose k : ℝ) * (p * t) ^ k * (1 - p) ^ (n - k)) :=
        Finset.sum_le_sum key
    _ ≤ ∑ k ∈ Finset.range (n + 1),
        t⁻¹ ^ (α * (n : ℝ)) * ((n.choose k : ℝ) * (p * t) ^ k * (1 - p) ^ (n - k)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun k _ _ => mul_nonneg hr (hnn k))
    _ = t⁻¹ ^ (α * (n : ℝ)) * ((1 - p) + p * t) ^ n := by
        rw [← Finset.mul_sum, add_comm (1 - p), add_pow]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
