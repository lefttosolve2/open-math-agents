import OMAStatements.S_arxiv_1803_03469

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main := by
  intro N q hmono hr
  by_cases hN : N ≤ 1
  · have hemp : Finset.Icc 1 (N - 1) = ∅ := by
      ext k
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    simp [hemp]
  have hN' : 1 ≤ N := by omega
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < N by omega))
  have hidx : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hidx]
  let A := (Finset.Ico 1 N).filter (fun k => 1 / Real.sqrt (N : ℝ) < |q (k+1) - q k|)
  have hdiff (k : ℕ) (hk : k ∈ Finset.Ico 1 N) : 0 ≤ q (k+1) - q k := by
    have hf := Finset.mem_Ico.mp hk
    exact sub_nonneg.mpr (hmono k (k + 1) hf.1 (by omega) (by omega))
  have hsum : (A.card : ℝ) / Real.sqrt (N : ℝ) ≤ 1 := by
    calc
      _ = ∑ k ∈ A, 1 / Real.sqrt (N : ℝ) := by simp [div_eq_mul_inv, nsmul_eq_mul]
      _ ≤ ∑ k ∈ A, (q (k+1) - q k) := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hk, hh⟩ := Finset.mem_filter.mp hk
        rw [abs_of_nonneg (hdiff k hk)] at hh
        exact hh.le
      _ ≤ ∑ k ∈ Finset.Ico 1 N, (q (k+1) - q k) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        exact fun k hk _ => hdiff k hk
      _ = q N - q 1 := Finset.sum_Ico_sub q hN'
      _ ≤ 1 := by linarith [(hr 1 le_rfl hN').1, (hr N hN' le_rfl).2]
  apply Nat.le_floor
  change (A.card : ℝ) ≤ _
  simpa only [one_mul] using (div_le_iff₀ hs).mp hsum
