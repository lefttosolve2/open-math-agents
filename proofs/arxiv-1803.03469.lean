import OMAStatements.S_arxiv_1803_03469
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main := by
  intro N q hmono hbd
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have : Finset.Icc 1 (N - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    simp [this]
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.2 (by positivity)
  have htel : ∀ m, ∑ k ∈ Finset.Icc 1 m, (q (k + 1) - q k) = q (m + 1) - q 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
  have hnn : ∀ k ∈ Finset.Icc 1 (N - 1), 0 ≤ q (k + 1) - q k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact sub_nonneg.2 (hmono k (k+1) hk.1 (by omega) (by omega))
  have h1 : (((Finset.Icc 1 (N - 1)).filter
      (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|)).card : ℝ) * (1 / Real.sqrt N)
      ≤ ∑ k ∈ (Finset.Icc 1 (N - 1)).filter
      (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|), (q (k + 1) - q k) := by
    rw [← nsmul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro k hk
    rw [Finset.mem_filter] at hk
    have := hnn k hk.1
    rw [abs_of_nonneg this] at hk
    exact hk.2.le
  have h2 : ∑ k ∈ (Finset.Icc 1 (N - 1)).filter
      (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|), (q (k + 1) - q k)
      ≤ ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k hk _ => hnn k hk)
  have h3 : ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) ≤ 1 := by
    rw [htel, show N - 1 + 1 = N by omega]
    have := (hbd N (by omega) le_rfl).2
    have := (hbd 1 le_rfl (by omega)).1
    linarith
  have h4 := h1.trans (h2.trans h3)
  rw [mul_one_div, div_le_one hsqrt] at h4
  exact Nat.le_floor h4
