import OMAStatements.S_arxiv_2203_05234
import Mathlib

-- Problem: arXiv 2203.05234, Lemma lem: a_k b_k (weighted Cesaro limit)
-- Credit: @yhay81
-- Proof: the error (sum a_k (b_k - L)) / (L A_N) is at most C_K / (L A_N) + eps / 2 in absolute
-- value, where |b_k - L| < eps L / 2 for k >= K and C_K = sum_{k <= K} a_k |b_k - L|; A_N -> oo.

open Filter Topology Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05234.main := by
  intro a b L ha _ hb hL hA
  set A : ℕ → ℝ := fun N => ∑ k ∈ Icc 1 N, a k with hAdef
  have hpos : ∀ᶠ N in atTop, 0 < A N := hA.eventually_gt_atTop 0
  -- the error term
  have key : Tendsto (fun N => (∑ k ∈ Icc 1 N, a k * (b k - L)) / (L * A N)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hεL : 0 < ε * L / 2 := by positivity
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hb _ hεL
    set C := ∑ k ∈ Icc 1 K, a k * |b k - L| with hC
    have hC0 : 0 ≤ C := sum_nonneg fun k hk => mul_nonneg (ha k (mem_Icc.1 hk).1) (abs_nonneg _)
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((tendsto_atTop.1 hA) (2 * C / (ε * L) + 1))
    refine ⟨max K N1, fun N hN => ?_⟩
    have hAN : 2 * C / (ε * L) + 1 ≤ A N := hN1 N (le_of_max_le_right hN)
    have hApos : 0 < A N := by
      have : 0 ≤ 2 * C / (ε * L) := by positivity
      linarith
    have bound : |∑ k ∈ Icc 1 N, a k * (b k - L)| ≤ C + ε * L / 2 * A N := by
      calc |∑ k ∈ Icc 1 N, a k * (b k - L)| ≤ ∑ k ∈ Icc 1 N, |a k * (b k - L)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Icc 1 N, ((if k ≤ K then a k * |b k - L| else 0) + ε * L / 2 * a k) := by
            apply sum_le_sum
            intro k hk
            have hak := ha k (mem_Icc.1 hk).1
            rw [abs_mul, abs_of_nonneg hak]
            split_ifs with hkK
            · nlinarith [abs_nonneg (b k - L)]
            · have := hK k (by omega)
              rw [Real.dist_eq] at this
              nlinarith
        _ = ∑ k ∈ (Icc 1 N).filter (· ≤ K), a k * |b k - L| + ε * L / 2 * A N := by
            rw [sum_add_distrib, sum_filter, ← mul_sum]
        _ ≤ C + ε * L / 2 * A N := by
            gcongr
            apply sum_le_sum_of_subset_of_nonneg
            · intro k hk
              simp only [mem_filter, mem_Icc] at hk ⊢
              omega
            · intro k hk _
              exact mul_nonneg (ha k (mem_Icc.1 hk).1) (abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : 0 < L * A N),
      div_lt_iff₀ (by positivity)]
    have h2 : 2 * C < ε * L * A N := by
      have : 2 * C / (ε * L) < A N := by linarith
      rw [div_lt_iff₀ (by positivity)] at this; linarith
    nlinarith
  have := key.const_add 1
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [hpos] with N hN
  have e1 : ∑ k ∈ Icc 1 N, a k * L = L * A N := by
    simp only [hAdef]; rw [mul_sum]; exact sum_congr rfl fun k _ => mul_comm _ _
  have e2 : ∑ k ∈ Icc 1 N, a k * (b k - L) = ∑ k ∈ Icc 1 N, a k * b k - L * A N := by
    rw [← e1, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [e1, e2]
  field_simp
  ring
