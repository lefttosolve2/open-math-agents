import OMAStatements.S_arxiv_2203_05234
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05234.main := by
  intro a b L ha hb hbL hL hA
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη : 0 < ε * L / 4 := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hbL _ hη
  set C : ℝ := ∑ k ∈ Finset.Icc 1 K, a k * |b k - L| with hCdef
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun k hk =>
    mul_nonneg (ha k (Finset.mem_Icc.mp hk).1) (abs_nonneg _))
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp ((tendsto_atTop.mp hA) (4 * C / (ε * L) + 1))
  refine ⟨N1, fun N hN => ?_⟩
  set A : ℝ := ∑ k ∈ Finset.Icc 1 N, a k with hAdef
  have hAbig : 4 * C / (ε * L) + 1 ≤ A := hN1 N hN
  have hApos : 0 < A := by
    have : 0 ≤ 4 * C / (ε * L) := by positivity
    linarith
  have hden : (∑ k ∈ Finset.Icc 1 N, a k * L) = L * A := by
    rw [hAdef, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  set S : ℝ := ∑ k ∈ Finset.Icc 1 N, a k * (b k - L) with hSdef
  have hnum : (∑ k ∈ Finset.Icc 1 N, a k * b k) = S + L * A := by
    rw [hSdef, hAdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  -- termwise bound
  have hterm : ∀ k ∈ Finset.Icc 1 N, |a k * (b k - L)| ≤
      ε * L / 4 * a k + (if k < K then a k * |b k - L| else 0) := by
    intro k hk
    have hak := ha k (Finset.mem_Icc.mp hk).1
    rw [abs_mul, abs_of_nonneg hak]
    split_ifs with hkK
    · have : a k * |b k - L| ≤ ε * L / 4 * a k + a k * |b k - L| := by
        have := mul_nonneg hη.le hak; linarith
      exact this
    · have hd := hK k (by omega)
      rw [Real.dist_eq] at hd
      have : a k * |b k - L| ≤ a k * (ε * L / 4) := mul_le_mul_of_nonneg_left hd.le hak
      linarith
  have hS : |S| ≤ ε * L / 4 * A + C := by
    calc |S| ≤ ∑ k ∈ Finset.Icc 1 N, |a k * (b k - L)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (ε * L / 4 * a k + (if k < K then a k * |b k - L| else 0)) :=
          Finset.sum_le_sum hterm
      _ = ε * L / 4 * A + ∑ k ∈ Finset.Icc 1 N, (if k < K then a k * |b k - L| else 0) := by
          rw [Finset.sum_add_distrib, hAdef, Finset.mul_sum]
      _ ≤ ε * L / 4 * A + C := by
          gcongr
          rw [← Finset.sum_filter, hCdef]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            rw [Finset.mem_filter, Finset.mem_Icc] at hk
            rw [Finset.mem_Icc]; omega
          · intro k hk _
            exact mul_nonneg (ha k (Finset.mem_Icc.mp hk).1) (abs_nonneg _)
  have hLA : 0 < L * A := mul_pos hL hApos
  rw [hnum, hden, Real.dist_eq]
  have : (S + L * A) / (L * A) - 1 = S / (L * A) := by field_simp; ring
  rw [this, abs_div, abs_of_pos hLA, div_lt_iff₀ hLA]
  have hCA : C ≤ ε * L / 4 * A := by
    have h1 : 4 * C / (ε * L) ≤ A := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  nlinarith
