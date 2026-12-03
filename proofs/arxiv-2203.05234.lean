import OMAStatements.S_arxiv_2203_05234
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05234.main := by
  intro a b L ha hb hbL hL hA
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε * L / 2 := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hbL _ hδ
  set C := ∑ k ∈ Finset.Icc 1 K, a k * |b k - L| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k hk =>
    mul_nonneg (ha k (Finset.mem_Icc.1 hk).1) (abs_nonneg _)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1
    ((tendsto_atTop.1 hA) (2 * C / (ε * L) + 1))
  refine ⟨max K N1, fun N hN => ?_⟩
  have hNK : K ≤ N := le_of_max_le_left hN
  have hAN := hN1 N (le_of_max_le_right hN)
  set A := ∑ k ∈ Finset.Icc 1 N, a k with hAdef
  have hApos : 0 < A := by
    have : 0 ≤ 2 * C / (ε * L) := by positivity
    linarith
  have hden : ∑ k ∈ Finset.Icc 1 N, a k * L = A * L := by rw [hAdef, Finset.sum_mul]
  have hdiff : ∑ k ∈ Finset.Icc 1 N, a k * b k - A * L =
      ∑ k ∈ Finset.Icc 1 N, a k * (b k - L) := by
    rw [← hden, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hterm : ∀ k ∈ Finset.Icc 1 N, |a k * (b k - L)| ≤
      (if k ≤ K then a k * |b k - L| else 0) + ε * L / 2 * a k := by
    intro k hk
    have hak := ha k (Finset.mem_Icc.1 hk).1
    rw [abs_mul, abs_of_nonneg hak]
    split_ifs with h
    · have : 0 ≤ ε * L / 2 * a k := by positivity
      linarith
    · have h2 := hK k (by omega)
      rw [Real.dist_eq] at h2
      nlinarith [abs_nonneg (b k - L)]
  have hsplit : ∑ k ∈ Finset.Icc 1 N, (if k ≤ K then a k * |b k - L| else 0) = C := by
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hbound : |∑ k ∈ Finset.Icc 1 N, a k * b k - A * L| ≤ C + ε * L / 2 * A := by
    rw [hdiff]
    calc |∑ k ∈ Finset.Icc 1 N, a k * (b k - L)|
        ≤ ∑ k ∈ Finset.Icc 1 N, |a k * (b k - L)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, ((if k ≤ K then a k * |b k - L| else 0) + ε * L / 2 * a k) :=
          Finset.sum_le_sum hterm
      _ = C + ε * L / 2 * A := by rw [Finset.sum_add_distrib, hsplit, ← Finset.mul_sum]
  have hAL : 0 < A * L := mul_pos hApos hL
  rw [Real.dist_eq, hden, div_sub_one hAL.ne', abs_div, abs_of_pos hAL, div_lt_iff₀ hAL]
  have h3 : 2 * C / (ε * L) * (ε * L) = 2 * C := by field_simp
  have h4 : 2 * C < A * (ε * L) := by
    have : 2 * C / (ε * L) < A := by linarith
    calc 2 * C = 2 * C / (ε * L) * (ε * L) := h3.symm
      _ < A * (ε * L) := by
        apply mul_lt_mul_of_pos_right this; positivity
  nlinarith
