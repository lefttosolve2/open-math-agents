import OMAStatements.S_arxiv_1803_03469
import Mathlib

theorem OMA.tele (q : ℕ → ℝ) : ∀ M : ℕ,
    ∑ k ∈ Finset.Icc 1 M, (q (k + 1) - q k) = q (M + 1) - q 1
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), OMA.tele q M]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main := by
  intro N q hm hb
  rcases Nat.lt_or_ge N 2 with h | h
  · have hE : Finset.Icc 1 (N - 1) = ∅ := by
      ext k
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    simp [hE]
  set S := (Finset.Icc 1 (N - 1)).filter
      (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|) with hS
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < N))
  have h1 : (S.card : ℝ) * (1 / Real.sqrt N) ≤ ∑ k ∈ S, |q (k + 1) - q k| := by
    have := Finset.card_nsmul_le_sum S (fun k => |q (k + 1) - q k|) (1 / Real.sqrt N)
      (fun k hk => le_of_lt (Finset.mem_filter.1 hk).2)
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ k ∈ S, |q (k + 1) - q k| ≤ ∑ k ∈ Finset.Icc 1 (N - 1), |q (k + 1) - q k| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)
  have h3 : ∑ k ∈ Finset.Icc 1 (N - 1), |q (k + 1) - q k|
      = ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact abs_of_nonneg (sub_nonneg.2 (hm k (k + 1) hk.1 (by omega) (by omega)))
  have h4 := OMA.tele q (N - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at h4
  have hq1 := (hb 1 le_rfl (by omega)).1
  have hqN := (hb N (by omega) le_rfl).2
  have h5 : (S.card : ℝ) * (1 / Real.sqrt N) ≤ 1 := by linarith
  rw [mul_one_div, div_le_one hN] at h5
  exact Nat.le_floor h5
