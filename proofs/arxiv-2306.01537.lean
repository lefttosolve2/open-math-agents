import OMAStatements.S_arxiv_2306_01537
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_01537.main := by
  intro n p α hp0 hp1 hpα hα1
  have hq0 : 0 < 1 - p := by linarith
  have hα0 : 0 < α := by linarith
  have h1α : 0 < 1 - α := by linarith
  set t := α * (1 - p) / ((1 - α) * p) with ht
  have ht1 : 1 ≤ t := by
    rw [ht, le_div_iff₀ (by positivity)]
    nlinarith
  have ht0 : 0 < t := by linarith
  have hinv : (1 - α) * p / (α * (1 - p)) = t⁻¹ := by rw [ht, inv_div]
  rw [hinv]
  have key : ∀ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => α * (n : ℝ) < (k : ℝ)),
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤
        (t⁻¹) ^ (α * (n : ℝ)) * ((n.choose k : ℝ) * (p * t) ^ k * (1 - p) ^ (n - k)) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hpow : t ^ (α * (n : ℝ)) ≤ t ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hk.2.le
    have hA : 0 < t ^ (α * (n : ℝ)) := Real.rpow_pos_of_pos ht0 _
    have hB : 0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by positivity
    rw [Real.inv_rpow ht0.le, mul_pow, ← Real.rpow_natCast t k]
    calc (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
        = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * 1 := by ring
      _ ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (t ^ (k : ℝ) / t ^ (α * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left ((one_le_div hA).2 hpow) hB
      _ = _ := by ring
  calc _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => α * (n : ℝ) < (k : ℝ)),
        (t⁻¹) ^ (α * (n : ℝ)) * ((n.choose k : ℝ) * (p * t) ^ k * (1 - p) ^ (n - k)) :=
        Finset.sum_le_sum key
    _ = (t⁻¹) ^ (α * (n : ℝ)) * ∑ k ∈ (Finset.range (n + 1)).filter
        (fun k : ℕ => α * (n : ℝ) < (k : ℝ)),
        ((n.choose k : ℝ) * (p * t) ^ k * (1 - p) ^ (n - k)) := by rw [Finset.mul_sum]
    _ ≤ (t⁻¹) ^ (α * (n : ℝ)) * ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (p * t) ^ k * (1 - p) ^ (n - k)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ => by positivity)) (by positivity)
    _ = (t⁻¹) ^ (α * (n : ℝ)) * ((1 - p) + p * t) ^ n := by
        rw [add_comm (1 - p) (p * t), add_pow]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        ring
