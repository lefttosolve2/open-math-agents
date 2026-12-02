import OMAStatements.S_arxiv_1803_03469
import Mathlib

namespace OMA.S_arxiv_1803_03469

private lemma sum_Icc_telescope (q : ℕ → ℝ) : ∀ m : ℕ,
    ∑ k ∈ Finset.Icc 1 m, (q (k + 1) - q k) = q (m + 1) - q 1 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hset, Finset.sum_insert hnot, ih]
    ring

private theorem w_main : ∀ (N : ℕ) (q : ℕ → ℝ),
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ N → q i ≤ q j) →
    (∀ k, 1 ≤ k → k ≤ N → 0 ≤ q k ∧ q k ≤ 1) →
    ((Finset.Icc 1 (N - 1)).filter
      (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|)).card ≤ ⌊Real.sqrt N⌋₊ := by
  intro N q hmono hbd
  let S := (Finset.Icc 1 (N - 1)).filter (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|)
  show S.card ≤ ⌊Real.sqrt N⌋₊
  by_cases hN : N ≤ 1
  · have hS : S = ∅ := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hS]
    simp
  · have hN2 : 2 ≤ N := by omega
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
    by_cases hSe : S = ∅
    · rw [hSe]; simp [Real.sqrt_nonneg]
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      have hterm_nonneg : ∀ k ∈ Finset.Icc 1 (N - 1), 0 ≤ q (k + 1) - q k := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have := hmono k (k + 1) hk.1 (Nat.le_succ k) (by omega)
        linarith
      have hlt : (S.card : ℝ) * (1 / Real.sqrt (N : ℝ)) < ∑ k ∈ S, (q (k + 1) - q k) := by
        calc (S.card : ℝ) * (1 / Real.sqrt (N : ℝ))
            = ∑ _k ∈ S, (1 / Real.sqrt (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ k ∈ S, (q (k + 1) - q k) := by
              refine Finset.sum_lt_sum_of_nonempty hSne fun k hk => ?_
              have hkI := (Finset.mem_filter.mp hk).1
              have hklt := (Finset.mem_filter.mp hk).2
              rwa [abs_of_nonneg (hterm_nonneg k hkI)] at hklt
      have hle_sum : ∑ k ∈ S, (q (k + 1) - q k) ≤ ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun k hk _ => hterm_nonneg k hk)
      have htele : ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) = q N - q 1 := by
        rw [sum_Icc_telescope, show N - 1 + 1 = N by omega]
      have hq1 := (hbd 1 le_rfl (by omega)).1
      have hqN := (hbd N (by omega) le_rfl).2
      have h1 : (S.card : ℝ) * (1 / Real.sqrt (N : ℝ)) < 1 := by linarith
      have h2 : (S.card : ℝ) / Real.sqrt (N : ℝ) < 1 := by
        rw [div_eq_mul_one_div]
        exact h1
      exact ((div_lt_one hsqrt_pos).mp h2).le

end OMA.S_arxiv_1803_03469

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main := OMA.S_arxiv_1803_03469.w_main
