import OMAStatements.S_arxiv_1803_03469
import Mathlib

open OMA.S_arxiv_1803_03469

namespace OMA.P_arxiv_1803_03469

/-- Telescoping: the gaps over [N − 1] add up to q(N) − q(1). -/
lemma tele (q : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) = q N - q 1 := by
  have h1 : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
    ext k; simp; omega
  rw [h1, Finset.sum_Ico_eq_sum_range]
  have := Finset.sum_range_sub (fun i => q (1 + i)) (N - 1)
  rw [show 1 + (N - 1) = N by omega] at this
  rw [← this]
  apply Finset.sum_congr rfl
  intro i _
  rw [show 1 + i + 1 = 1 + (i + 1) by ring]

end OMA.P_arxiv_1803_03469

/-- Each gap in S exceeds 1/√N and all gaps are nonnegative, so |S|/√N ≤ q(N) − q(1) ≤ 1. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main := by
  intro N q hmono hbd
  set S := (Finset.Icc 1 (N - 1)).filter (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|) with hS
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨k0, hk0⟩ := Finset.card_pos.1 hpos
  have hk0' : k0 ∈ Finset.Icc 1 (N - 1) := (Finset.mem_filter.1 hk0).1
  rw [Finset.mem_Icc] at hk0'
  have hN : 1 ≤ N := by omega
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have gap_nonneg : ∀ k ∈ Finset.Icc 1 (N - 1), 0 ≤ q (k + 1) - q k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have := hmono k (k + 1) hk.1 (by omega) (by omega)
    linarith
  have hsum1 : (S.card : ℝ) * (1 / Real.sqrt N) ≤ ∑ k ∈ S, (q (k + 1) - q k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro k hk
    have hk1 := (Finset.mem_filter.1 hk)
    rw [abs_of_nonneg (gap_nonneg k hk1.1)] at hk1
    exact hk1.2.le
  have hsum2 : ∑ k ∈ S, (q (k + 1) - q k) ≤ ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k hk _ => gap_nonneg k hk)
  rw [OMA.P_arxiv_1803_03469.tele q N hN] at hsum2
  have hqN := hbd N hN le_rfl
  have hq1 := hbd 1 le_rfl hN
  have hle : (S.card : ℝ) ≤ Real.sqrt N := by
    have h3 : (S.card : ℝ) * (1 / Real.sqrt N) ≤ 1 := by linarith
    rw [mul_one_div, div_le_one hsq] at h3
    exact h3
  exact Nat.le_floor hle
